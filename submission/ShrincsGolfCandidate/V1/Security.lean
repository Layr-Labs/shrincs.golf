import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.Extraction
import ShrincsGolfCandidate.V1.BlindCore
import ShrincsGolfCandidate.V1.SecCodec
import ShrincsGolfCandidate.V1.SecTransfer
import ShrincsGolfCandidate.V1.SecBlindGame
import ShrincsGolfCandidate.V1.SecAdvance
import ShrincsGolfCandidate.V1.SecCoverage
import ShrincsGolfCandidate.V1.SecReuseRisk
import ShrincsGolfCandidate.V1.SecFinalTransfer
import ShrincsGolfCandidate.V1.SecPlantedTransfer

namespace ShrincsGolfCandidate.V1.Security

open ShrincsGolf OracleComp OracleComp.EvalDist Requests

set_option linter.constructorNameAsVariable false

def V1OutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v1KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output = (Spec.v1SignStructF h sk msg).map Spec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.v1VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none)

def V1CallsLowerBound : Prop :=
  (∀ h sk, 342783 ≤ Spec.hashCalls h (Images.submission.run .keygen sk)) ∧
  (∀ h sk msg, Spec.signCallsF h sk msg ≤ Spec.hashCalls h (Images.submission.run .sign (sk, msg))) ∧
  (∀ h msg pk sig, Spec.verifyCallsF h msg (Spec.decodeSig sig) ≤ Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)))

/-- The fixed-oracle V1 functions, with the costs used by the reduction. -/
def entries (h : Hash) : SecTransfer.Entries Images.submission.sizes
  | .keygen, sk => (some (Spec.v1KeygenF h sk), 342783)
  | .sign, (sk, msg) => ((Spec.v1SignStructF h sk msg).map Spec.encodeSig,
      Spec.signCallsF h sk msg)
  | .verify, (msg, pk, sig) =>
    (if Spec.v1VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none,
      Spec.verifyCallsF h msg (Spec.decodeSig sig))

attribute [local irreducible] Submission.run Spec.v1KeygenF Spec.v1SignStructF
  Spec.v1VerifyStructF Spec.signCallsF Spec.verifyCallsF Spec.encodeSig

private theorem calls_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    SecTransfer.calls h p = Spec.hashCalls h p := rfl

private theorem refines_entries (href : V1OutputRefines) (hcalls : V1CallsLowerBound)
    (h : Hash) : SecTransfer.EntryRefines h Images.submission (entries h) := by
  intro p input
  rw [calls_eq]
  cases p with
  | keygen => exact ⟨href.1 h input, hcalls.1 h input⟩
  | sign =>
    obtain ⟨sk, msg⟩ := input
    exact ⟨href.2.1 h sk msg, hcalls.2.1 h sk msg⟩
  | verify =>
    obtain ⟨msg, pk, sig⟩ := input
    exact ⟨href.2.2 h msg pk sig, hcalls.2.2 h msg pk sig⟩

/-- Transfer the measured RV64IM win event to the ideal fixed-answer programs.
    The extra coordinates let the reduction sample queries used outside the
    original machine execution. -/
theorem experiment_dom (href : V1OutputRefines) (hcalls : V1CallsLowerBound)
    (a : Adversary Images.submission.sizes) (extra : Finset Query) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
        SecTransfer.idealExperiment Images.submission entries a extra] :=
  SecTransfer.idealExperiment_dom Images.submission entries (refines_entries href hcalls) a extra Q

/-- The ideal experiment with separately sampled secret seeds, public labels, and grind prefixes, still evaluated against one shared residual table. -/
noncomputable def plantedExperiment (a : Adversary Images.submission.sizes) :
    ProbComp (Bool × Nat) :=
  let E := SecTransfer.footprint (SecTransfer.count (Images.submission.game a) 0) ∪
    SecPlanting.structuredQueries
  do
    let sk ← $ᵗ SecretKey
    let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
    let rows ← $ᵗ SecPlanting.Words SecBlindGame.Address
    let grinds ← $ᵗ (SecBlindGame.Address → BitVec 16 → BitVec 256)
    let base ← $ᵗ SecPlanting.Words E
    let h := SecFinalTransfer.plantedReference E Finset.subset_union_right sk seeds rows
      (SecFinalTransfer.restrictGrinds grinds) base
    (SecTransfer.specGameWithKey h (entries h) a sk).run 0

set_option maxRecDepth 8192 in
theorem planted_experiment_dom (href : V1OutputRefines) (hcalls : V1CallsLowerBound)
    (a : Adversary Images.submission.sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | plantedExperiment a] := by
  refine (experiment_dom href hcalls a SecPlanting.structuredQueries Q).trans_eq ?_
  have law : 𝒮[SecTransfer.idealExperiment Images.submission entries a SecPlanting.structuredQueries] =
      𝒮[plantedExperiment a] := by
    let E := SecTransfer.footprint (SecTransfer.count (Images.submission.game a) 0) ∪
      SecPlanting.structuredQueries
    have all : SecPlanting.structuredQueries ⊆ E := Finset.subset_union_right
    simp only [SecTransfer.idealExperiment, SecTransfer.specGame_run_key, plantedExperiment]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' ($ᵗ SecretKey)
    intro sk
    refine (SecFinalTransfer.plantedReference_law E all sk
      (fun h => (SecTransfer.specGameWithKey h (entries h) a sk).run 0)).trans ?_
    apply evalSPMF_bind_congr' _
    intro seeds
    apply evalSPMF_bind_congr' _
    intro rows
    let run (grinds : SecPlanting.Words SecBlindGame.GrindSite) : ProbComp (Bool × Nat) := do
      let base ← $ᵗ SecPlanting.Words E
      let h := SecFinalTransfer.plantedReference E all sk seeds rows grinds base
      (SecTransfer.specGameWithKey h (entries h) a sk).run 0
    change 𝒮[($ᵗ SecPlanting.Words SecBlindGame.GrindSite) >>= run] =
      𝒮[($ᵗ (SecBlindGame.Address → BitVec 16 → BitVec 256)) >>= fun grinds =>
        run (SecFinalTransfer.restrictGrinds grinds)]
    have same := congrArg (fun law => law >>= fun t => 𝒮[run t])
      SecFinalTransfer.restrictGrinds_uniform
    simpa only [← evalSPMF_bind, bind_map_left] using same.symm
  rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]

/-- A call budget below the key-generation charge leaves no winning runs. -/
theorem security_below_keygen (href : V1OutputRefines) (hcalls : V1CallsLowerBound)
    (a : Adversary Images.submission.sizes) (Q : Nat) (small : Q < 342783) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] = 0 := by
  apply le_antisymm _ zero_le
  refine (experiment_dom href hcalls a ∅ Q).trans ?_
  rw [SecTransfer.idealExperiment, probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun g => le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq
    (SecCoverage.mean_const _ _)
  intro r hr hrWin
  exact (not_le_of_gt small) ((SecTransfer.specGame_keygen_cost _ _ a 342783 (fun _ => le_rfl) r hr).trans hrWin.2)

/-- The measured ideal verification entry can be run as the explicit public
    verifier trace, with the same result and number of hash calls. -/
theorem ideal_verify_run (h : Hash) (msg : Message) (pk : PublicKey) (wire : Bytes 4602) (used : Nat) :
    (SecTransfer.fixedRun h (liftM (SecBlindGame.verifyOracle msg pk (Spec.decodeSig wire)))).run used =
      pure ((entries h .verify (msg, pk, wire)).1.isSome,
        used + (entries h .verify (msg, pk, wire)).2) := by
  rw [SecTransfer.fixedRun_lift, calls_eq, SecBlindGame.eval_verifyOracle, SecBlindGame.calls_verifyOracle]
  cases he : Spec.v1VerifyStructF h msg pk (Spec.decodeSig wire) with
  | false => simp [entries, he]
  | true => simp [entries, he]; rfl

/-- If the extracted structured signature is the signer's result, its wire
    representation is exactly the one returned by signing. -/
theorem signing_wire (h : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes 4602)
    (hs : Spec.v1SignStructF h sk msg = some (Spec.decodeSig sig)) :
    (Spec.v1SignStructF h sk msg).map Spec.encodeSig = some sig := by
  rw [hs, Option.map_some, SecCodec.encodeSig_decodeSig]

open SecFinalTransfer (unpack_low unpack_high)

theorem uniform_loNode (target : Node) :
    Pr[fun value : BitVec 256 => loNode value = target | ($ᵗ BitVec 256)] = BlindCore.risk := by
  have he (x : BitVec 256) :
      loNode x = target ↔ x.extractLsb' 0 128 = Spec.packNode target := by
    constructor
    · intro h
      simpa only [Spec.packNode_unpackNode] using congrArg Spec.packNode ((unpack_low x).trans h)
    · intro h
      rw [← unpack_low, h, Spec.unpackNode_packNode]
  simp only [he]
  exact BlindCore.uniform_low_answer _

theorem uniform_hiNode (target : Node) :
    Pr[fun value : BitVec 256 => hiNode value = target | ($ᵗ BitVec 256)] = BlindCore.risk := by
  have he (x : BitVec 256) :
      hiNode x = target ↔ x.extractLsb' 128 128 = Spec.packNode target := by
    constructor
    · intro h
      simpa only [Spec.packNode_unpackNode] using congrArg Spec.packNode ((unpack_high x).trans h)
    · intro h
      rw [← unpack_high, h, Spec.unpackNode_packNode]
  simp only [he]
  exact BlindCore.uniform_high_answer _

def inputNode (q : Query) : Node :=
  (Extraction.firstBlockWord q 2, Extraction.firstBlockWord q 3)

theorem inputNode_secret (kind layer pair : Nat) (tree : BitVec 64) (seed : Node) :
    inputNode (reqPrfSecret kind layer pair tree seed) = seed := by
  simp only [inputNode, reqPrfSecret, Extraction.firstBlockWord_qBlock1]
  rfl

theorem inputNode_prfMsg (key : Node) (msg : Message) :
    inputNode (reqPrfMsg key msg) = key := by
  simp only [inputNode, reqPrfMsg, Extraction.firstBlockWord_qBlock1]
  rfl

theorem inputNode_hMsg (rand : Node) (msg : Message) :
    inputNode (reqHMsg rand msg) = rand := by
  simp only [inputNode, reqHMsg, Extraction.firstBlockWord_qBlock1]
  rfl

def SecretRequest (sk : SecretKey) (q : Query) : Prop :=
  (∃ subkind layer pair tree, reqPrfSecret subkind layer pair tree (Spec.skSeed sk) = q) ∨
    (∃ msg, reqPrfMsg (Spec.skPrf sk) msg = q)

noncomputable def keyRate (q : Query) : ENNReal :=
  if tagOf q = 1 ∨ tagOf q = 2 then BlindCore.risk else 0

noncomputable def advanceRate (q : Query) : ENNReal :=
  if tagOf q = 3 then BlindCore.risk else 0

noncomputable def reuseRate (q : Query) : ENNReal :=
  if tagOf q = 3 then ((2 : ENNReal) ^ (129 : Nat))⁻¹ else 0

noncomputable def bindingRate (q : Query) : ENNReal :=
  if tagOf q = 0 then 2 * BlindCore.risk else 0

/-- A raw query can match at most one of the two PRF domains. Its payload
    fixes the corresponding key half before any answer is returned. -/
theorem key_guess (q : Query) :
    Pr[fun sk : SecretKey => SecretRequest sk q | ($ᵗ SecretKey)] ≤ keyRate q := by
  by_cases h1 : tagOf q = 1
  · rw [keyRate, if_pos (Or.inl h1)]
    refine (probEvent_mono ?_).trans (uniform_loNode (inputNode q)).le
    intro sk _ hs
    rcases hs with ⟨subkind, layer, pair, tree, rfl⟩ | ⟨m, rfl⟩
    · rw [inputNode_secret]
      rfl
    · rw [tagOf_reqPrfMsg] at h1
      cases h1
  · by_cases h2 : tagOf q = 2
    · rw [keyRate, if_pos (Or.inr h2)]
      refine (probEvent_mono ?_).trans (uniform_hiNode (inputNode q)).le
      intro sk _ hs
      rcases hs with ⟨subkind, layer, pair, tree, rfl⟩ | ⟨m, rfl⟩
      · rw [tagOf_reqPrfSecret] at h2
        cases h2
      · rw [inputNode_prfMsg]
        rfl
    · have h (sk : SecretKey) : ¬ SecretRequest sk q := by
        rintro (⟨subkind, layer, pair, tree, rfl⟩ | ⟨m, rfl⟩)
        · exact h1 (tagOf_reqPrfSecret _ _ _ _ _)
        · exact h2 (tagOf_reqPrfMsg _ _)
      simp [keyRate, h1, h2, h]

/-- A raw digest query fixes the only randomizer that can match it. -/
theorem advance_guess (q : Query) (msg : Message) :
    Pr[fun x : BitVec 256 => reqHMsg (loNode x) msg = q | ($ᵗ BitVec 256)] ≤ advanceRate q := by
  by_cases h : tagOf q = 3
  · rw [advanceRate, if_pos h]
    refine (probEvent_mono ?_).trans (uniform_loNode (inputNode q)).le
    intro x _ hx
    rw [← hx, inputNode_hMsg]
  · have noHit (x : BitVec 256) : reqHMsg (loNode x) msg ≠ q := by
      rintro rfl
      exact h (tagOf_reqHMsg _ _)
    simp [advanceRate, h, noHit]

private theorem reuse_le_risk : ((2 : ENNReal) ^ (129 : Nat))⁻¹ ≤ BlindCore.risk := by
  apply ENNReal.inv_le_inv.mpr
  exact pow_le_pow_right₀ (by norm_num) (by decide)

private noncomputable def reuseCap (q : Query) : ENNReal :=
  if tagOf q = 3 then BlindCore.risk else 0

private theorem reuseRate_le_cap (q : Query) : reuseRate q ≤ reuseCap q := by
  by_cases ht : tagOf q = 3
  · rw [reuseRate, reuseCap, if_pos ht, if_pos ht]
    exact reuse_le_risk
  · simp [reuseRate, reuseCap, ht]

private theorem rates_with_cap (q : Query) :
    keyRate q + advanceRate q + reuseCap q + bindingRate q ≤ 2 * BlindCore.risk := by
  by_cases h0 : tagOf q = 0
  · simp [keyRate, advanceRate, reuseCap, bindingRate, h0]
  · by_cases h1 : tagOf q = 1
    · simp [keyRate, advanceRate, reuseCap, bindingRate, h1, two_mul]
    · by_cases h2 : tagOf q = 2
      · simp [keyRate, advanceRate, reuseCap, bindingRate, h2, two_mul]
      · by_cases h3 : tagOf q = 3 <;>
          simp [keyRate, advanceRate, reuseCap, bindingRate, h0, h1, h2, h3, two_mul]

theorem one_call_rates (q : Query) :
    keyRate q + advanceRate q + reuseRate q + bindingRate q ≤ 2 * BlindCore.risk :=
  (add_le_add (add_le_add le_rfl (reuseRate_le_cap q)) le_rfl).trans (rates_with_cap q)

/-- Local conditions on a completed verification trace. -/
structure VerificationChecks (h : Hash) (sk : SecretKey) (msg : Message) (sig : Spec.Sig) : Prop where
  fors : let digest := Spec.parseDigest (h (reqHMsg sig.rand msg))
    Extraction.ForsChecks h sk digest.1 digest.2 sig
  layers : let digest := Spec.parseDigest (h (reqHMsg sig.rand msg))
    ∀ roots, roots 0 = loNode (h (reqForsCompress digest.1 (Extraction.forsRoots h digest.1 digest.2 sig))) →
      Extraction.VerifyPath h sig digest.1 roots →
      ∀ l : Fin 5, Extraction.LayerChecks h sk (sig.layers l) l
        (Extraction.treeAt digest.1 (l.val + 1)) (Extraction.leafAt digest.1 l.val)
        (roots l.val) (Extraction.childAt h sk digest.1 l.val)

/-- Without a local binding failure, a fresh accepted signature must use
    exposed FORS leaves if its digest query was never programmed by signing. -/
theorem terminal_coverage (h : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 4602) (log : SigningLog Images.submission.sizes)
    (exposed : BitVec 64 → Fin 8 → Nat → Prop)
    (accepted : Spec.v1VerifyStructF h msg (Spec.v1KeygenF h sk) (Spec.decodeSig wire) = true)
    (fresh : ¬ log.Contains msg wire)
    (checks : VerificationChecks h sk msg (Spec.decodeSig wire))
    (source :
      let s := Spec.decodeSig wire
      let digest := Spec.parseDigest (h (reqHMsg s.rand msg))
      (s.rand = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)) ∧
        ∃ e ∈ log, e.1 = msg ∧ e.2 = (Spec.v1SignStructF h sk msg).map Spec.encodeSig) ∨
      (∀ k, (s.fors k).skLeaf = Spec.forsSecretF h sk digest.1 k (digest.2 k) →
        exposed digest.1 k (digest.2 k))) :
    let digest := Spec.parseDigest (h (reqHMsg (Spec.decodeSig wire).rand msg))
    ∀ k, exposed digest.1 k (digest.2 k) := by
  let s := Spec.decodeSig wire
  have fields := Extraction.accepted_fields h sk msg s accepted checks.fors checks.layers
  rcases source with ⟨rand, e, mem, emsg, response⟩ | leaves
  · have hs := Extraction.sign_of_canonical h sk msg s rand fields
    have hw := signing_wire h sk msg wire hs
    exact False.elim (fresh ⟨e, mem, emsg, response.trans hw⟩)
  · dsimp only
    intro k
    exact leaves k (congrArg Spec.ForsTreeSig.skLeaf (congrFun fields.1 k))

private theorem twice_risk : 2 * BlindCore.risk = ((2 : ENNReal) ^ (127 : Nat))⁻¹ := by
  have hn : (2 : ENNReal) ≠ 0 := by norm_num
  have ht : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hp : (2 : ENNReal) ^ (127 : Nat) ≠ 0 := pow_ne_zero _ hn
  change (2 : ENNReal) * ((2 : ENNReal) ^ (127 + 1 : Nat))⁻¹ = _
  rw [pow_succ, ENNReal.mul_inv (Or.inl hp) (Or.inr hn)]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hn ht, mul_one]

private theorem trace_budget_with_reuse (receipt : Query → ENNReal)
    (cap : ∀ q, receipt q ≤ reuseCap q) (qs : List Query) (Q : Nat) (budget : qs.length ≤ Q) :
    (qs.map keyRate).sum + (qs.map advanceRate).sum + (qs.map receipt).sum +
      (qs.map bindingRate).sum ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  simp only [← List.sum_map_add, SECURITY_BITS, div_eq_mul_inv, ← twice_risk]
  have sum_le (xs : List Query) :
      (xs.map (fun q => keyRate q + advanceRate q + receipt q + bindingRate q)).sum ≤
        (xs.length : ENNReal) * (2 * BlindCore.risk) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * (2 * BlindCore.risk))]
      exact add_le_add ((add_le_add (add_le_add le_rfl (cap q)) le_rfl).trans (rates_with_cap q)) ih
  exact (sum_le qs).trans (mul_le_mul' (by exact_mod_cast budget) le_rfl)

/-- Summing the four allowances along a bounded query trace costs at most
    one unit of the competition security bound per query. -/
theorem trace_budget (qs : List Query) (Q : Nat) (budget : qs.length ≤ Q) :
    (qs.map keyRate).sum + (qs.map advanceRate).sum + (qs.map reuseRate).sum +
      (qs.map bindingRate).sum ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS :=
  trace_budget_with_reuse reuseRate reuseRate_le_cap qs Q budget

/-- A fixed transcript independent of the key can be checked against the key
    in one draw. Repeated raw calls retain their charges. -/
theorem key_trace (qs : List Query) :
    Pr[fun sk : SecretKey => ∃ q ∈ qs, SecretRequest sk q | ($ᵗ SecretKey)] ≤
      (qs.map keyRate).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (key_guess q) ih)

/-- Before the first signing request for a message, the randomizer is uniform
    even when the previous public oracle queries were selected adaptively. -/
theorem advance_trace (qs : List Query) (msg : Message) :
    Pr[fun x : BitVec 256 => reqHMsg (loNode x) msg ∈ qs | ($ᵗ BitVec 256)] ≤
      (qs.map advanceRate).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (advance_guess q msg) ih)

/-- Averaging over the hidden key after the blind transcript has been drawn
    charges exactly the PRF-domain calls in that transcript. -/
theorem key_trace_bound {α : Type} (p : ProbComp α) (qs : α → List Query) :
    Pr[fun z : α × SecretKey => ∃ q ∈ qs z.1, SecretRequest z.2 q |
      (p >>= fun z => (fun sk => (z, sk)) <$> ($ᵗ SecretKey))] ≤
      expectedValue p (fun z => ((qs z).map keyRate).sum) := by
  rw [probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro z
  rw [probEvent_map]
  exact key_trace (qs z)

/-- The probability of overwriting a queried digest is bounded by the previous
    raw calls that can address this first signing request. -/
theorem first_signing_advance (s : SecAdvance.State) (msg : Message) (qs : List Query)
    (prior : ∀ r, SecAdvance.advance s msg r → SecAdvance.digestQuery msg r ∈ qs) :
    Pr[SecAdvance.advance s msg | SecAdvance.draw] ≤ (qs.map advanceRate).sum := by
  refine (probEvent_mono (fun r _ hr => prior r hr)).trans ?_
  change Pr[(fun x => reqHMsg (loNode x) msg ∈ qs) ∘ Prod.fst | SecAdvance.draw] ≤ _
  rw [← probEvent_map, probEvent_def, SecAdvance.draw_randomizer, ← probEvent_def]
  exact advance_trace qs msg

section AdvanceMonitor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open OracleSpec
open SecCoverage (mean_bind mean_pure mean_const mean_indicator)

private def AdvanceMark (s : SecAdvance.State) :
    (q : SecAdvance.TapeSpec.Domain) → SecAdvance.TapeSpec.Range q → Prop
  | .inr m, r => s.signed m = none ∧ SecAdvance.advance s m r
  | _, _ => False

private noncomputable def ledger (s : SecAdvance.State) (qs : List Query) :
    SecAdvance.TapeSpec.Domain → List Query
  | .inl (.inr q) => q :: qs
  | .inr m => if s.signed m = none then SecAdvance.settle m qs else qs
  | _ => qs

private noncomputable def advanceCost (s : SecAdvance.State) (qs : List Query) :
    SecAdvance.TapeSpec.Domain → ENNReal
  | .inr m => if s.signed m = none then ((SecAdvance.pending m qs).map advanceRate).sum else 0
  | _ => 0

private theorem advance_balance (s : SecAdvance.State) (qs : List Query) (q : SecAdvance.TapeSpec.Domain) :
    advanceCost s qs q + ((ledger s qs q).map advanceRate).sum =
      ((SecCoverage.probes q).map advanceRate).sum + (qs.map advanceRate).sum := by
  cases q with
  | inl w => cases w <;> simp [ledger, advanceCost, SecCoverage.probes]
  | inr m =>
    by_cases h : s.signed m = none
    · simpa only [ledger, advanceCost, h, if_true, SecCoverage.probes, List.map_nil, List.sum_nil, zero_add]
        using SecAdvance.ledger_partition advanceRate m qs
    · simp [ledger, advanceCost, SecCoverage.probes, h]

private theorem advance_step (s : SecAdvance.State) (qs : List Query) (inv : SecAdvance.Covers s qs)
    (q : SecAdvance.TapeSpec.Domain) :
    Pr[fun z => AdvanceMark s q z.1 | (SecAdvance.programmed q).run s] ≤ advanceCost s qs q := by
  cases q with
  | inl w => cases w <;> simp [AdvanceMark, advanceCost]
  | inr m =>
    cases h : s.signed m with
    | some row => simp [AdvanceMark, h, advanceCost]
    | none =>
      simp only [AdvanceMark, advanceCost, h, true_and, if_true, SecAdvance.programmed,
        SecAdvance.signFrom, StateT.run, Functor.map_map, probEvent_map, Function.comp_def]
      exact first_signing_advance s m (SecAdvance.pending m qs) (SecAdvance.pending_covers inv m h)

private theorem advance_covers (s : SecAdvance.State) (qs : List Query) (inv : SecAdvance.Covers s qs)
    (q : SecAdvance.TapeSpec.Domain) (out : SecAdvance.TapeSpec.Range q × SecAdvance.State)
    (run : out ∈ support ((SecAdvance.programmed q).run s)) : SecAdvance.Covers out.2 (ledger s qs q) := by
  cases q with
  | inl w =>
    cases w with
    | inl n =>
      simp only [SecAdvance.programmed, SecAdvance.ordinary, StateT.run, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact inv
    | inr q => exact SecAdvance.raw_covers inv q out run
  | inr m =>
    cases h : s.signed m with
    | some row =>
      simp only [SecAdvance.programmed, StateT.run, SecAdvance.signFrom, h, map_pure, mem_support_pure_iff] at run
      subst out
      simpa only [ledger, h, reduceCtorEq, if_false] using inv
    | none =>
      simp only [SecAdvance.programmed, StateT.run, SecAdvance.signFrom, h, Functor.map_map, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      simpa only [Function.comp_def, ledger, h, if_true] using SecAdvance.install_covers inv m r

private structure AdvanceObserved (α : Type) where
  output : α
  state : SecAdvance.State
  calls : List Query
  hit : Bool

private noncomputable def advanceObserved {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    SecAdvance.State → ProbComp (AdvanceObserved α) := by
  classical
  exact OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← (SecAdvance.programmed q).run s
    (fun z => {z with
      calls := SecCoverage.probes q ++ z.calls
      hit := decide (AdvanceMark s q v) || z.hit}) <$> rec v s') p

private theorem advance_charge {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecAdvance.State) (qs : List Query) (inv : SecAdvance.Covers s qs) :
    Pr[fun z => z.hit = true | advanceObserved p s] ≤
      expectedValue (advanceObserved p s) (fun z => (z.calls.map advanceRate).sum) + (qs.map advanceRate).sum := by
  classical
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure a => simp [advanceObserved, construct_pure]
  | query_bind q k ih =>
    simp only [advanceObserved, construct_query_bind]
    let next := (SecAdvance.programmed q).run s
    let rest (x : SecAdvance.TapeSpec.Range q × SecAdvance.State) := advanceObserved (k x.1) x.2
    let mark (x : SecAdvance.TapeSpec.Range q × SecAdvance.State) (z : AdvanceObserved α) :=
      {z with
        calls := SecCoverage.probes q ++ z.calls
        hit := decide (AdvanceMark s q x.1) || z.hit}
    change Pr[fun z => z.hit = true | next >>= fun x => mark x <$> rest x] ≤
      expectedValue (next >>= fun x => mark x <$> rest x) (fun z => (z.calls.map advanceRate).sum) + (qs.map advanceRate).sum
    rw [probEvent_bind_eq_expectedValue, mean_bind]
    simp only [map_eq_pure_bind, mean_bind, mean_pure, mark, List.map_append, List.sum_append,
      expectedValue_add, mean_const, add_assoc]
    rw [add_left_comm, ← advance_balance s qs q, ← add_assoc, add_right_comm]
    let unpaid := ((ledger s qs q).map advanceRate).sum
    calc
      _ ≤ expectedValue next (fun x =>
          expectedValue (rest x) (fun z => (z.calls.map advanceRate).sum) + unpaid +
            if AdvanceMark s q x.1 then 1 else 0) := by
        apply expectedValue_mono_of_support
        intro x hx
        rw [← map_eq_pure_bind, probEvent_map]
        by_cases hit : AdvanceMark s q x.1
        · simp only [hit, if_true]
          exact probEvent_le_one.trans le_add_self
        · simp only [hit, if_false, decide_false, Bool.false_or, add_zero, Function.comp_def]
          exact ih x.1 x.2 (ledger s qs q) (advance_covers s qs inv q x hx)
      _ = _ + unpaid + Pr[fun z => AdvanceMark s q z.1 | next] := by
        simp only [expectedValue_add, mean_const, mean_indicator]
      _ ≤ _ := add_le_add le_rfl (advance_step s qs inv q)

/-- The prior-digest event is paid for by the raw-query transcript. The
    ledger discharges each pending query at the signer's first use of its message. -/
theorem advance_monitor_bound {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    Pr[fun z => z.hit = true | advanceObserved p SecAdvance.initial] ≤
      expectedValue (advanceObserved p SecAdvance.initial) (fun z => (z.calls.map advanceRate).sum) := by
  simpa only [List.map_nil, List.sum_nil, add_zero] using
    advance_charge p SecAdvance.initial [] SecAdvance.covers_initial

private theorem advanceObserved_query {α : Type} (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (s : SecAdvance.State) :
    advanceObserved ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s =
      ((SecAdvance.programmed q).run s >>= fun x =>
        (fun z => {z with
          calls := SecCoverage.probes q ++ z.calls
          hit := @decide (AdvanceMark s q x.1) (Classical.propDecidable _) || z.hit}) <$>
        advanceObserved (k x.1) x.2) := by
  simp only [advanceObserved, construct_query_bind]

/-- The signer in the shared-cache digest game reads an existing public H_MSG
    entry when its fresh randomizer addresses one. -/
def sharedDigestHandler : QueryImpl SecAdvance.TapeSpec (StateT SecAdvance.State ProbComp)
  | .inl q => SecAdvance.ordinary q
  | .inr m => fun s =>
    match s.signed m with
    | some r => pure (r, s)
    | none => (fun r =>
        let row := SecAdvance.sharedRow s m r
        (row, SecAdvance.install s m row)) <$> SecAdvance.draw

/-- Couple the adaptive shared-cache interaction with the programmed signing
    interaction, charging a divergence only to a first-signing advance event. -/
theorem sharedDigest_transfer {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecAdvance.State) (event : α → Prop) :
    Pr[fun z => event z.1 | (simulateQ sharedDigestHandler p).run s] ≤
      Pr[fun z => event z.output ∨ z.hit = true | advanceObserved p s] := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [advanceObserved, construct_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, advanceObserved_query]
    cases q with
    | inl w =>
      simp only [sharedDigestHandler, SecAdvance.programmed, probEvent_bind_eq_expectedValue]
      apply expectedValue_mono
      intro x
      rw [probEvent_map]
      simpa only [Function.comp_def, AdvanceMark, decide_false, Bool.false_or] using ih x.1 x.2
    | inr m =>
      cases hs : s.signed m with
      | some r =>
        simp only [sharedDigestHandler, SecAdvance.programmed, StateT.run, SecAdvance.signFrom,
          hs, pure_bind, map_pure, probEvent_map, Function.comp_def, AdvanceMark,
          reduceCtorEq, false_and, decide_false, Bool.false_or]
        exact ih r s
      | none =>
        simp only [sharedDigestHandler, SecAdvance.programmed, StateT.run, SecAdvance.signFrom,
          hs, Functor.map_map, bind_map_left, probEvent_bind_eq_expectedValue, probEvent_map,
          Function.comp_def, AdvanceMark, true_and]
        apply expectedValue_mono
        intro r
        by_cases hit : SecAdvance.advance s m r
        · simp [hit]
        · simpa only [StateT.run, SecAdvance.sharedRow_eq s m r hit, hit, decide_false, Bool.false_or] using
            ih r (SecAdvance.install s m r)

end AdvanceMonitor

/-- A fresh accepted signature on a clear path is covered by the signing tape
    if each of its exposed FORS leaves comes from a row already on that tape. -/
theorem terminal_tape_coverage (h : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 4602) (log : SigningLog Images.submission.sizes) (history : List (BitVec 256))
    (accepted : Spec.v1VerifyStructF h msg (Spec.v1KeygenF h sk) (Spec.decodeSig wire) = true)
    (fresh : ¬ log.Contains msg wire)
    (checks : VerificationChecks h sk msg (Spec.decodeSig wire))
    (source :
      let s := Spec.decodeSig wire
      let digest := Spec.parseDigest (h (reqHMsg s.rand msg))
      (s.rand = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)) ∧
        ∃ e ∈ log, e.1 = msg ∧ e.2 = (Spec.v1SignStructF h sk msg).map Spec.encodeSig) ∨
      (∀ k, (s.fors k).skLeaf = Spec.forsSecretF h sk digest.1 k (digest.2 k) →
        ∃ d ∈ history, (Spec.parseDigest d).1 = digest.1 ∧
          (Spec.parseDigest d).2 k = digest.2 k)) :
    SecCoverage.Covered (history.map SecCoverage.fields)
      (SecCoverage.fields (h (reqHMsg (Spec.decodeSig wire).rand msg))) := by
  rw [SecCoverage.covered_parse]
  exact ⟨SecBlindGame.accepted_powField h msg (Spec.v1KeygenF h sk) (Spec.decodeSig wire) accepted,
    terminal_coverage h sk msg wire log
      (fun tree k idx => ∃ d ∈ history, (Spec.parseDigest d).1 = tree ∧
        (Spec.parseDigest d).2 k = idx) accepted fresh checks source⟩

/-- A terminal digest on a clear trace must either have come from signing or
    lack a covered combination of exposed FORS leaves. Both cases exclude a
    fresh accepted signature when the binding checks hold. -/
theorem terminal_clear (h : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 4602) (log : SigningLog Images.submission.sizes)
    (state : SecAdvance.State) (history : List (BitVec 256))
    (accepted : Spec.v1VerifyStructF h msg (Spec.v1KeygenF h sk) (Spec.decodeSig wire) = true)
    (fresh : ¬ log.Contains msg wire) (checks : VerificationChecks h sk msg (Spec.decodeSig wire))
    (digest_cached : let q := reqHMsg (Spec.decodeSig wire).rand msg; state.cache q = some (h q))
    (digest_clear : SecCoverage.GoodCache (history.map SecCoverage.fields) state)
    (logged : ∀ m r, state.signed m = some r →
      loNode r.1 = loNode (h (reqPrfMsg (Spec.skPrf sk) m)) ∧
        ∃ e ∈ log, e.1 = m ∧ e.2 = (Spec.v1SignStructF h sk m).map Spec.encodeSig)
    (leaves :
      let s := Spec.decodeSig wire
      let digest := Spec.parseDigest (h (reqHMsg s.rand msg))
      ∀ k, (s.fors k).skLeaf = Spec.forsSecretF h sk digest.1 k (digest.2 k) →
        ∃ d ∈ history, (Spec.parseDigest d).1 = digest.1 ∧ (Spec.parseDigest d).2 k = digest.2 k) : False := by
  let sig := Spec.decodeSig wire
  let q := reqHMsg sig.rand msg
  have covered := terminal_tape_coverage h sk msg wire log history accepted fresh checks (Or.inr leaves)
  obtain ⟨m, row, signed, source⟩ := digest_clear q (h q) (tagOf_reqHMsg _ _) digest_cached covered
  change reqHMsg (loNode row.1) m = reqHMsg sig.rand msg at source
  have hp := @Extraction.hMsg_input_injective (loNode row.1, m) (sig.rand, msg) source
  have hm : m = msg := congrArg Prod.snd hp
  subst m
  obtain ⟨rnd, e, mem, emsg, response⟩ := logged msg row signed
  have rand : sig.rand = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)) := (congrArg Prod.fst hp).symm.trans rnd
  have canonical := Extraction.accepted_fields h sk msg sig accepted checks.fors checks.layers
  have exactSig := Extraction.sign_of_canonical h sk msg sig rand canonical
  exact fresh ⟨e, mem, emsg, response.trans (signing_wire h sk msg wire exactSig)⟩

section BlindExperiment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open OracleSpec Digits
open SecBlindGame (Address)

abbrev BlindProgram := OracleComp (BlindCore.Blind Address)
abbrev V1Adversary := Adversary Images.submission.sizes

structure BlindState where
  circuit : SecBlindGame.State Address := SecBlindGame.initial
  digests : SecAdvance.State := SecAdvance.initial
  tape : List SecAdvance.Row
  log : SigningLog Images.submission.sizes := []
  trace : List Query := []
  remaining : Nat
  advanced : Bool := false
  covered : Bool := false

structure BlindParameters where
  high : BlindCore.Table Address
  grinds : Address → BlindCore.GrindPrefix
  history : List SecCoverage.Fields

def coins {α : Type} (p : ProbComp α) : BlindProgram α :=
  simulateQ (fun n => (BlindCore.Blind Address).query (.inl (.inl (.inl n)))) p

theorem coins_answer {α : Type} (g : BlindCore.Table Address) (p : ProbComp α) :
    simulateQ (BlindCore.answer g) (coins p) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [coins]
  | query_bind n k ih =>
    simp only [coins, simulateQ_bind, simulateQ_spec_query, BlindCore.answer, BlindCore.observe]
    exact bind_congr fun x => ih x

def disclose {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : BlindState) : BlindProgram (α × BlindState) := do
  let (x, circuit) ← (simulateQ SecBlindGame.receiptOracle p).run s.circuit
  return (x, {s with circuit})

noncomputable def blindHash (params : BlindParameters) (q : Query) (s : BlindState) :
    BlindProgram (Option (BitVec 256) × BlindState) := by
  classical
  exact if s.remaining = 0 then pure (none, s) else do
    let charged := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    if tagOf q = 3 then
      let (x, digests) ← coins (SecAdvance.raw q s.digests)
      let covered := s.covered || decide (s.digests.cache q = none ∧
        SecCoverage.Covered params.history (SecCoverage.fields x))
      return (some x, {charged with digests, covered})
    else
      match SecBlindGame.decodeGrind q with
      | none =>
        let (x, circuit) ← SecBlindGame.request SecBlindGame.decodeFrame params.high q s.circuit
        return (some x, {charged with circuit})
      | some input =>
        let x ← SecBlindGame.grindRequest params.grinds q input s.circuit
        let g := params.grinds input.position
        let usePlant := s.circuit.seen input.child = some input.payload ∧ input.ctr.toNat ≤ g.last.toNat
        let cache := if usePlant then s.circuit.cache else s.circuit.cache.cacheQuery q x
        return (some x, {charged with circuit := {s.circuit with cache}})

def signingGrind (params : BlindParameters) (tree : BitVec 64) (l : Fin 5) :
    BlindCore.GrindPrefix :=
  params.grinds (SecBlindGame.grindPosition l.val (Extraction.leafAt tree l.val)
    (Extraction.treeAt tree (l.val + 1)))

def grindSuccess (g : BlindCore.GrindPrefix) : Bool :=
  let d := loNode (g.answer g.last)
  decide (digitSum d.1 d.2 = TARGET_SUM)

def signingCharges (grind : Fin 5 → Option (BitVec 16 × Node)) : Nat :=
  let steps (l : Fin 5) := match grind l with
    | some (ctr, _) => ctr.toNat + 1
    | none => 65536
  match grind 0 with
  | none => 65536
  | some _ => steps 0 + 342783 +
  match grind 1 with
  | none => 65536
  | some _ => steps 1 + 342783 +
  match grind 2 with
  | none => 65536
  | some _ => steps 2 + 342783 +
  match grind 3 with
  | none => 65536
  | some _ => steps 3 + 342783 +
  match grind 4 with
  | none => 65536
  | some _ => steps 4 + 342783

def signingGrindResult (params : BlindParameters) (tree : BitVec 64) (l : Fin 5) :
    Option (BitVec 16 × Node) :=
  let g := signingGrind params tree l
  if grindSuccess g then some (g.last, loNode (g.answer g.last)) else none

def signingCost (params : BlindParameters) (tree : BitVec 64) : Nat :=
  signingCharges (signingGrindResult params tree)

noncomputable def blindReply (params : BlindParameters) (row : SecAdvance.Row) :
    OracleComp SecBlindGame.ReceiptSpec (Option (Bytes 4602)) := by
  classical
  let tree := (Spec.parseDigest row.2).1
  exact if ∀ l, grindSuccess (signingGrind params tree l) then
    (fun sig => some (Spec.encodeSig sig)) <$> SecBlindGame.signReceipt (loNode row.1) row.2 (fun l =>
      let g := signingGrind params tree l
      (g.last, loNode (g.answer g.last)))
  else pure none

theorem grind_result (h : Hash) (sk : SecretKey) (params : BlindParameters)
    (tree : BitVec 64) (l : Fin 5)
    (installed : SecFinalTransfer.InstalledPrefix h l.val (Extraction.leafAt tree l.val)
      (Extraction.treeAt tree (l.val + 1)) (Extraction.childAt h sk tree l.val)
      (signingGrind params tree l)) :
    Spec.grindCtrF h l.val (Extraction.leafAt tree l.val) (Extraction.treeAt tree (l.val + 1))
      (Extraction.childAt h sk tree l.val) =
      if grindSuccess (signingGrind params tree l) then
        some ((signingGrind params tree l).last,
          loNode ((signingGrind params tree l).answer (signingGrind params tree l).last))
      else none := by
  rw [SecFinalTransfer.grind_of_prefix _ _ _ _ _ _ installed]
  by_cases h : SecFinalTransfer.grindValid
      ((signingGrind params tree l).answer (signingGrind params tree l).last) <;>
    simp [grindSuccess, SecFinalTransfer.grindValid] at h ⊢

attribute [local irreducible] Spec.grindCtrF Spec.parseDigest signingGrind grindSuccess

attribute [local irreducible] evalWithAnswerFn SecBlindGame.signReceipt SecBlindGame.forsReceipt
  SecBlindGame.layerReceipt Extraction.honestForsTree Extraction.honestLayer

theorem signing_reply_agrees (h : Hash) (sk : SecretKey) (msg : Message)
    (params : BlindParameters) (row : SecAdvance.Row) (g : BlindCore.Table Address)
    (randomizer : loNode row.1 = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)))
    (digest : h (reqHMsg (loNode row.1) msg) = row.2)
    (labels : SecFinalTransfer.InstalledCircuit h sk g params.high)
    (installed : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix h l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h sk t l.val)
        (signingGrind params t l)) :
    evalWithAnswerFn g (blindReply params row) =
      (Spec.v1SignStructF h sk msg).map Spec.encodeSig := by
  classical
  let t := (Spec.parseDigest row.2).1
  let answer (l : Fin 5) := ((signingGrind params t l).last,
    loNode ((signingGrind params t l).answer (signingGrind params t l).last))
  let grind (l : Fin 5) := Spec.grindCtrF h l.val (Extraction.leafAt t l.val)
    (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h sk t l.val)
  have hg (l : Fin 5) : grind l = if grindSuccess (signingGrind params t l) then
      some (answer l) else none := grind_result h sk params t l (installed l)
  by_cases good : ∀ l : Fin 5, grindSuccess (signingGrind params t l)
  · have reply : blindReply params row = (fun sig => some (Spec.encodeSig sig)) <$>
        SecBlindGame.signReceipt (loNode row.1) row.2 answer := by
      unfold blindReply
      exact if_pos good
    rw [reply, evalWithAnswerFn_map]
    let sig := evalWithAnswerFn g (SecBlindGame.signReceipt (loNode row.1) row.2 answer)
    have sig_eq : sig = {
        rand := loNode row.1
        fors := fun k => evalWithAnswerFn g (SecBlindGame.forsReceipt t k ((Spec.parseDigest row.2).2 k))
        layers := fun l => evalWithAnswerFn g (SecBlindGame.layerReceipt t l (answer l)) } :=
      SecBlindGame.eval_signReceipt g (loNode row.1) row.2 answer
    change some (Spec.encodeSig sig) = _
    have rand : sig.rand = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)) :=
      (congrArg Spec.Sig.rand sig_eq).trans randomizer
    have digest' : h (reqHMsg sig.rand msg) = row.2 :=
      (congrArg (fun s => h (reqHMsg s msg)) (congrArg Spec.Sig.rand sig_eq)).trans digest
    have hs := Extraction.sign_of_canonical h sk msg sig rand (by
      dsimp only
      rw [digest']
      refine ⟨?_, ?_⟩
      · rw [sig_eq]
        exact funext fun k => SecFinalTransfer.installed_forsReceipt labels t k
          ((Spec.parseDigest row.2).2 k) (SecFinalTransfer.forsIndex_lt row.2 k)
      · intro l
        refine ⟨answer l, (hg l).trans (if_pos (good l)), ?_⟩
        rw [sig_eq]
        exact SecFinalTransfer.installed_layerReceipt labels t l (answer l))
    rw [hs, Option.map_some]
  · have hnone : Spec.v1SignStructF h sk msg = none := by
      unfold Spec.v1SignStructF
      rw [← randomizer]
      dsimp only
      rw [digest]
      change (grind 0 >>= fun a => grind 1 >>= fun b => grind 2 >>= fun c =>
        grind 3 >>= fun d => grind 4 >>= fun e => pure _) = none
      push Not at good
      obtain ⟨l, hl⟩ := good
      have fail : grind l = none := (hg l).trans (if_neg hl)
      fin_cases l
      all_goals
        first
        | rw [show grind 0 = none from fail]
        | rw [show grind 1 = none from fail]
        | rw [show grind 2 = none from fail]
        | rw [show grind 3 = none from fail]
        | rw [show grind 4 = none from fail]
      all_goals try rfl
      all_goals cases grind 0 <;> try rfl
      all_goals cases grind 1 <;> try rfl
      all_goals cases grind 2 <;> try rfl
      all_goals cases grind 3 <;> rfl
    have reply : blindReply params row = pure none := by
      unfold blindReply
      exact if_neg good
    rw [reply, evalWithAnswerFn_pure, hnone, Option.map_none]

/-- The signing charge includes the full search of the first failed layer. -/
theorem signing_cost_agrees (h : Hash) (sk : SecretKey) (msg : Message)
    (params : BlindParameters) (row : SecAdvance.Row)
    (randomizer : loNode row.1 = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)))
    (digest : h (reqHMsg (loNode row.1) msg) = row.2)
    (installed : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix h l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h sk t l.val)
        (signingGrind params t l)) :
    Spec.signCallsF h sk msg = 1474554 + signingCost params (Spec.parseDigest row.2).1 := by
  let t := (Spec.parseDigest row.2).1
  let search (l : Fin 5) := Spec.grindCtrF h l.val (Extraction.leafAt t l.val)
    (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h sk t l.val)
  have hg (l : Fin 5) : search l = signingGrindResult params t l :=
    grind_result h sk params t l (installed l)
  unfold Spec.signCallsF
  rw [← randomizer]
  dsimp only
  rw [digest]
  change 1474554 + signingCharges search = 1474554 + signingCharges (signingGrindResult params t)
  exact congrArg (fun results => 1474554 + signingCharges results) (funext hg)

theorem signing_entry_eq (h₁ h₂ : Hash) (sk : SecretKey) (msg : Message)
    (params : BlindParameters) (row : SecAdvance.Row) (g : BlindCore.Table Address)
    (prf₁ : loNode row.1 = loNode (h₁ (reqPrfMsg (Spec.skPrf sk) msg)))
    (prf₂ : loNode row.1 = loNode (h₂ (reqPrfMsg (Spec.skPrf sk) msg)))
    (digest₁ : h₁ (SecAdvance.digestQuery msg row) = row.2)
    (digest₂ : h₂ (SecAdvance.digestQuery msg row) = row.2)
    (labels₁ : SecFinalTransfer.InstalledCircuit h₁ sk g params.high)
    (labels₂ : SecFinalTransfer.InstalledCircuit h₂ sk g params.high)
    (prefix₁ : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix h₁ l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h₁ sk t l.val) (signingGrind params t l))
    (prefix₂ : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix h₂ l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h₂ sk t l.val) (signingGrind params t l)) :
    entries h₁ .sign (sk, msg) = entries h₂ .sign (sk, msg) :=
  Prod.ext
    ((signing_reply_agrees h₁ sk msg params row g prf₁ digest₁ labels₁ prefix₁).symm.trans
      (signing_reply_agrees h₂ sk msg params row g prf₂ digest₂ labels₂ prefix₂))
    ((signing_cost_agrees h₁ sk msg params row prf₁ digest₁ prefix₁).trans
      (signing_cost_agrees h₂ sk msg params row prf₂ digest₂ prefix₂).symm)

theorem fixed_sign_entry (base : Hash) (sk : SecretKey) (msg : Message)
    (params : BlindParameters) (row : SecAdvance.Row) (g : BlindCore.Table Address)
    (labels : SecFinalTransfer.InstalledCircuit base sk g params.high)
    (grinds : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix base l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt base sk t l.val) (signingGrind params t l))
    {state : SecAdvance.State} (coherent : SecAdvance.Coherent state)
    (assigned : state.signed msg = some row) :
    entries (SecFinalTransfer.signedHash base sk state) .sign (sk, msg) =
      (evalWithAnswerFn g (blindReply params row), 1474554 + signingCost params (Spec.parseDigest row.2).1) := by
  let h := SecFinalTransfer.signedHash base sk state
  obtain ⟨prf, digest⟩ := SecFinalTransfer.signedHash_signing_row base sk coherent msg row assigned
  let randomizer : loNode row.1 = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)) := (congrArg loNode prf).symm
  have prefixes (l : Fin 5) := SecPlantedTransfer.signedHash_prefix labels state _ l _ (grinds l)
  exact Prod.ext
    (signing_reply_agrees h sk msg params row g randomizer digest
      (SecFinalTransfer.signedHash_installed labels) prefixes).symm
    (signing_cost_agrees h sk msg params row randomizer digest prefixes)

noncomputable def finishSign (params : BlindParameters) (msg : Message)
    (row : SecAdvance.Row) (s : BlindState) :
    BlindProgram (Option (Option (Bytes 4602)) × BlindState) := do
  let cost := 1474554 + signingCost params (Spec.parseDigest row.2).1
  if cost > s.remaining then return (none, s)
  let (sig, state) ← disclose (blindReply params row) {s with remaining := s.remaining - cost}
  return (some sig, {state with log := ⟨msg, sig⟩ :: state.log})

theorem disclose_fixed {α : Type} (g : BlindCore.Table Address) (residual : Hash)
    (p : OracleComp SecBlindGame.ReceiptSpec α) (s : BlindState) (bad : Bool) :
    ∃ c : SecBlindGame.State Address, c.cache = s.circuit.cache ∧
      (SecBlindGame.Sound g s.circuit.seen → SecBlindGame.Sound g c.seen) ∧
      (simulateQ (BlindCore.fixedMonitor g residual) (disclose p s)).run (s.circuit.seen, bad) =
        pure ((evalWithAnswerFn g p, {s with circuit := c}), c.seen, bad) := by
  obtain ⟨c, same, sound, effect⟩ := SecFinalTransfer.receipt_run_fixed g residual p s.circuit bad
  refine ⟨c, same, sound, ?_⟩
  simp only [disclose, simulateQ_bind, StateT.run_bind]
  rw [effect]
  rfl

/-- Once a signing row is installed, the charged blind signing step produces
    the ideal wire reply and preserves the residual cache. -/
theorem finishSign_fixed (h residual : Hash) (sk : SecretKey) (msg : Message)
    (params : BlindParameters) (row : SecAdvance.Row) (g : BlindCore.Table Address) (s : BlindState)
    (bad : Bool)
    (randomizer : loNode row.1 = loNode (h (reqPrfMsg (Spec.skPrf sk) msg)))
    (digest : h (reqHMsg (loNode row.1) msg) = row.2)
    (labels : SecFinalTransfer.InstalledCircuit h sk g params.high)
    (installed : ∀ l : Fin 5,
      let t := (Spec.parseDigest row.2).1
      SecFinalTransfer.InstalledPrefix h l.val (Extraction.leafAt t l.val)
        (Extraction.treeAt t (l.val + 1)) (Extraction.childAt h sk t l.val)
        (signingGrind params t l))
    (budget : (entries h .sign (sk, msg)).2 ≤ s.remaining) :
    ∃ c : SecBlindGame.State Address, c.cache = s.circuit.cache ∧
      (SecBlindGame.Sound g s.circuit.seen → SecBlindGame.Sound g c.seen) ∧
      let reply := (entries h .sign (sk, msg)).1
      let next := {s with
        circuit := c
        remaining := s.remaining - (entries h .sign (sk, msg)).2
        log := ⟨msg, reply⟩ :: s.log}
      (simulateQ (BlindCore.fixedMonitor g residual) (finishSign params msg row s)).run (s.circuit.seen, bad) =
        pure ((some reply, next), c.seen, bad) := by
  let cost := 1474554 + signingCost params (Spec.parseDigest row.2).1
  have charged : (entries h .sign (sk, msg)).2 = cost := signing_cost_agrees h sk msg params row
    randomizer digest installed
  have affordable : ¬ cost > s.remaining := not_lt_of_ge (charged ▸ budget)
  let funded := {s with remaining := s.remaining - cost}
  obtain ⟨c, same, sound, effect⟩ := disclose_fixed g residual (blindReply params row) funded bad
  have result : evalWithAnswerFn g (blindReply params row) = (entries h .sign (sk, msg)).1 :=
    signing_reply_agrees h sk msg params row g randomizer digest labels installed
  refine ⟨c, same, sound, ?_⟩
  simp only [finishSign, show ¬ 1474554 + signingCost params (Spec.parseDigest row.2).1 > s.remaining
    from affordable, if_false, simulateQ_bind, StateT.run_bind]
  change ((simulateQ (BlindCore.fixedMonitor g residual) (disclose (blindReply params row) funded)).run
    (s.circuit.seen, bad) >>= _) = _
  rw [effect, pure_bind, result, simulateQ_pure, StateT.run_pure, charged]

noncomputable def blindSign (params : BlindParameters) (msg : Message) (s : BlindState) :
    BlindProgram (Option (Option (Bytes 4602)) × BlindState) := by
  classical
  exact if s.log.length ≥ LIFETIME then pure (none, s) else do
    let (row, digests, tape) ← coins (SecAdvance.signFrom s.digests msg s.tape)
    let advanced := s.advanced || decide (s.digests.signed msg = none ∧ SecAdvance.advance s.digests msg row)
    finishSign params msg row {s with digests, tape, advanced}

noncomputable def blindHandler (params : BlindParameters) :
    (q : (World + SigningSpec Images.submission.sizes).Domain) →
      BlindState → BlindProgram (Option ((World + SigningSpec Images.submission.sizes).Range q) × BlindState)
  | .inl (.inl n), s => (fun x => (some x, s)) <$> (BlindCore.Blind Address).query (.inl (.inl (.inl n)))
  | .inl (.inr q), s => blindHash params q s
  | .inr msg, s => blindSign params msg s

noncomputable def blindRun {α : Type} (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) :
    BlindState → BlindProgram (Option α × BlindState) :=
  OracleComp.construct (fun a s => pure (some a, s)) (fun q _ rec s => do
    let (x, s') ← blindHandler params q s
    match x with | none => pure (none, s') | some v => rec v s') p

def initialBlind (tape : List SecAdvance.Row) (Q : Nat) : BlindState :=
  {tape, remaining := Q - 342783}

attribute [local irreducible] initialBlind

/-- The signer and verifier share the programmed cache. Only public calls
    and calls in the verifier enter the trace, while all honest work is
    debited from the accepted execution's budget. -/
noncomputable def blindExperiment (a : V1Adversary) (params : BlindParameters)
    (tape : List SecAdvance.Row) (Q : Nat) : BlindProgram (Bool × BlindState) := by
  classical
  exact do
    let start := initialBlind tape Q
    if Q < 342783 then return (false, start)
    let (pk, s) ← disclose SecBlindGame.keygenReceipt start
    let (final, s) ← blindRun params (a pk) s
    let some (some f) := final | return (false, s)
    let verify : OracleComp (World + SigningSpec Images.submission.sizes) Bool :=
      liftM (liftM (SecBlindGame.verifyOracle f.message pk (Spec.decodeSig f.signature)) : OracleComp World Bool)
    let (accepted, s) ← blindRun params verify s
    return (accepted.getD false && decide (¬ s.log.Contains f.message f.signature), s)

attribute [local irreducible] blindReply signingCost

def tally (s : BlindState) : Nat := s.trace.length + s.remaining

theorem disclose_tally {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : BlindState) (out : α × BlindState) (run : out ∈ support (disclose p s)) :
    tally out.2 = tally s := by
  simp only [disclose, mem_support_bind_iff, mem_support_pure_iff] at run
  obtain ⟨⟨_, _⟩, _, rfl⟩ := run
  rfl

theorem blindHash_tally (params : BlindParameters) (q : Query) (s : BlindState)
    (out : Option (BitVec 256) × BlindState) (run : out ∈ support (blindHash params q s)) :
    tally out.2 ≤ tally s := by
  by_cases empty : s.remaining = 0
  · simp only [blindHash, empty, if_true, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  · have paid : (q :: s.trace).length + (s.remaining - 1) ≤ tally s := by
      simp only [tally, List.length_cons]
      omega
    by_cases tag : tagOf q = 3
    · simp only [blindHash, empty, if_false, tag, if_true, mem_support_bind_iff, mem_support_pure_iff] at run
      obtain ⟨⟨_, _⟩, _, rfl⟩ := run
      exact paid
    · cases decoded : SecBlindGame.decodeGrind q <;>
        simp only [blindHash, empty, if_false, tag, decoded, mem_support_bind_iff, mem_support_pure_iff] at run
      · obtain ⟨⟨_, _⟩, _, rfl⟩ := run
        exact paid
      · obtain ⟨_, _, rfl⟩ := run
        exact paid

/-- Every fresh digest read in the blind game is charged using the density
    of the held-fixed signing tape. -/
theorem blindHash_coverage_charge (g : BlindCore.Table Address) (params : BlindParameters)
    (q : Query) (s : BlindState) (clear : s.covered = false) :
    Pr[fun z => z.2.covered = true | simulateQ (BlindCore.answer g) (blindHash params q s)] ≤
      SecCoverage.rate params.history q := by
  classical
  by_cases empty : s.remaining = 0
  · simp [blindHash, empty, clear]
  by_cases tag : tagOf q = 3
  · simp only [blindHash, empty, if_false, tag, if_true, simulateQ_bind, simulateQ_pure,
      coins_answer, clear, Bool.false_or]
    rw [← map_eq_pure_bind, probEvent_map]
    simp only [Function.comp_def, decide_eq_true_eq]
    rw [SecCoverage.rate, if_pos tag]
    exact SecCoverage.raw_coverage_charge params.history s.digests q
  · suffices zero : Pr[fun z => z.2.covered = true |
        simulateQ (BlindCore.answer g) (blindHash params q s)] = 0 by rw [zero]; exact zero_le
    rw [probEvent_eq_zero_iff]
    intro z run
    have support := BlindCore.answer_support g (blindHash params q s) run
    cases decoded : SecBlindGame.decodeGrind q <;>
      simp only [blindHash, empty, if_false, tag, decoded, mem_support_bind_iff, mem_support_pure_iff] at support
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := support
      simp [clear]
    · obtain ⟨_, _, rfl⟩ := support
      simp [clear]

theorem blindSign_tally (params : BlindParameters) (msg : Message) (s : BlindState)
    (out : Option (Option (Bytes 4602)) × BlindState) (run : out ∈ support (blindSign params msg s)) :
    tally out.2 ≤ tally s := by
  classical
  by_cases lifetime : s.log.length ≥ LIFETIME
  · simp only [blindSign, lifetime, if_true, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  · simp only [blindSign, lifetime, if_false, mem_support_bind_iff, finishSign] at run
    obtain ⟨⟨row, digests, tape⟩, _, run⟩ := run
    let cost := 1474554 + signingCost params (Spec.parseDigest row.2).1
    by_cases exceeds : cost > s.remaining
    · simp only [show 1474554 + signingCost params (Spec.parseDigest row.2).1 > s.remaining
          from exceeds, if_true, mem_support_pure_iff] at run
      subst out
      exact le_rfl
    · simp only [show ¬ 1474554 + signingCost params (Spec.parseDigest row.2).1 > s.remaining
          from exceeds, if_false, mem_support_bind_iff, mem_support_pure_iff] at run
      obtain ⟨⟨sig, state⟩, hs, rfl⟩ := run
      let advanced := s.advanced || decide (s.digests.signed msg = none ∧ SecAdvance.advance s.digests msg row)
      let charged := {s with digests, tape, remaining := s.remaining - cost, advanced}
      change (sig, state) ∈ support (disclose (blindReply params row) charged) at hs
      change tally state ≤ tally s
      have h : tally state = tally charged := by
        unfold disclose at hs
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hs
        obtain ⟨⟨_, circuit⟩, _, he⟩ := hs
        have hs' : state = {charged with circuit} := congrArg Prod.snd he
        rw [hs']
        rfl
      rw [h]
      exact Nat.add_le_add_left (Nat.sub_le s.remaining cost) s.trace.length

theorem blindHandler_tally (params : BlindParameters)
    (q : (World + SigningSpec Images.submission.sizes).Domain) (s : BlindState)
    (out : Option ((World + SigningSpec Images.submission.sizes).Range q) × BlindState)
    (run : out ∈ support (blindHandler params q s)) : tally out.2 ≤ tally s := by
  cases q with
  | inr msg => exact blindSign_tally params msg s out run
  | inl w =>
    cases w with
    | inr q => exact blindHash_tally params q s out run
    | inl n =>
      simp only [blindHandler, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact le_rfl

theorem blindRun_tally {α : Type} (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) (s : BlindState)
    (out : Option α × BlindState) (run : out ∈ support (blindRun params p s)) : tally out.2 ≤ tally s := by
  induction p using OracleComp.inductionOn generalizing s out with
  | pure a =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨x, after⟩, hs, htail⟩ := run
    have hb := blindHandler_tally params q s (x, after) hs
    cases x with
    | none =>
      rw [mem_support_pure_iff] at htail
      subst out
      exact hb
    | some v => exact (ih v after out htail).trans hb

/-- The measured budget bounds all raw calls on the blind trace, including
    final verification and runs that are cut off. -/
theorem blindExperiment_public_budget (a : V1Adversary) (params : BlindParameters) (tape : List SecAdvance.Row)
    (Q : Nat) (out : Bool × BlindState) (run : out ∈ support (blindExperiment a params tape Q)) :
    out.2.trace.length ≤ Q - 342783 := by
  let start := initialBlind tape Q
  have hstart : tally start ≤ Q - 342783 := by
    simp only [start, initialBlind, tally, List.length_nil, zero_add, le_refl]
  by_cases small : Q < 342783
  · simp only [blindExperiment, small, if_true, mem_support_pure_iff] at run
    subst out
    simp only [initialBlind, List.length_nil, Nat.zero_le]
  · simp only [blindExperiment, small, if_false, mem_support_bind_iff] at run
    obtain ⟨⟨pk, s⟩, hp, ⟨final, after⟩, hf, terminal⟩ := run
    have h₁ := (disclose_tally SecBlindGame.keygenReceipt start (pk, s) hp).le.trans hstart
    have h₂ := (blindRun_tally params _ s _ hf).trans h₁
    rcases final with _ | (_ | f)
    · rw [mem_support_pure_iff] at terminal
      subst out
      exact (Nat.le_add_right _ _).trans h₂
    · rw [mem_support_pure_iff] at terminal
      subst out
      exact (Nat.le_add_right _ _).trans h₂
    · rw [mem_support_bind_iff] at terminal
      obtain ⟨⟨accepted, after'⟩, hv, hw⟩ := terminal
      rw [mem_support_pure_iff] at hw
      subst out
      exact (Nat.le_add_right _ _).trans ((blindRun_tally params _ after _ hv).trans h₂)

theorem blindExperiment_trace (a : V1Adversary) (params : BlindParameters) (tape : List SecAdvance.Row)
    (Q : Nat) (out : Bool × BlindState) (run : out ∈ support (blindExperiment a params tape Q)) :
    out.2.trace.length ≤ Q :=
  (blindExperiment_public_budget a params tape Q out run).trans (Nat.sub_le Q 342783)

private noncomputable def coverageFee (params : BlindParameters) (s : BlindState) : ENNReal :=
  (s.trace.map (SecCoverage.rate params.history)).sum

private abbrev CoverageRun {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (s : BlindState) (p : BlindProgram (α × BlindState)) :=
  SecReuseRisk.CoverageCharge (simulateQ (BlindCore.answer g) p) s (coverageFee params)
    (fun s => s.covered = true)

private theorem coverage_of_step {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (s : BlindState) (p : BlindProgram (α × BlindState)) (calls : List Query)
    (recorded : ∀ z ∈ support p, z.2.trace = calls ++ s.trace)
    (charge : s.covered = false →
      Pr[fun z => z.2.covered = true | simulateQ (BlindCore.answer g) p] ≤
        (calls.map (SecCoverage.rate params.history)).sum) :
    CoverageRun g params s p := by
  let cost := (calls.map (SecCoverage.rate params.history)).sum
  have fee (z : α × BlindState) (hz : z ∈ support (simulateQ (BlindCore.answer g) p)) :
      coverageFee params z.2 = cost + coverageFee params s := by
    rw [coverageFee, recorded z (BlindCore.answer_support g p hz), List.map_append, List.sum_append]
    rfl
  constructor
  · intro z hz
    rw [fee z hz]
    exact le_add_self
  · intro clear
    rw [expectedValue_congr_of_support fee, SecCoverage.mean_const]
    exact add_le_add (charge (Bool.eq_false_iff.mpr clear)) le_rfl

private theorem coverage_of_unchanged {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (s : BlindState) (p : BlindProgram (α × BlindState))
    (unchanged : ∀ z ∈ support p, z.2.trace = s.trace ∧ z.2.covered = s.covered) :
    CoverageRun g params s p := by
  refine coverage_of_step g params s p [] (fun z hz => (unchanged z hz).1) ?_
  intro clear
  simp only [List.map_nil, List.sum_nil]
  apply le_of_eq
  rw [probEvent_eq_zero_iff]
  intro z hz
  rw [(unchanged z (BlindCore.answer_support g p hz)).2, clear]
  decide

private theorem disclose_unchanged {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : BlindState) (z : α × BlindState) (hz : z ∈ support (disclose p s)) :
    z.2.trace = s.trace ∧ z.2.covered = s.covered := by
  simp only [disclose, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨⟨_, _⟩, _, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

private theorem sign_unchanged (params : BlindParameters) (msg : Message) (s : BlindState)
    (z : Option (Option (Bytes 4602)) × BlindState) (hz : z ∈ support (blindSign params msg s)) :
    z.2.trace = s.trace ∧ z.2.covered = s.covered := by
  classical
  by_cases lifetime : s.log.length ≥ LIFETIME
  · simp only [blindSign, lifetime, if_true, mem_support_pure_iff] at hz
    subst z
    exact ⟨rfl, rfl⟩
  · simp only [blindSign, lifetime, if_false, mem_support_bind_iff, finishSign] at hz
    obtain ⟨⟨row, digests, tape⟩, _, rest⟩ := hz
    split at rest
    · rw [mem_support_pure_iff] at rest
      subst z
      exact ⟨rfl, rfl⟩
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
      obtain ⟨⟨_, after⟩, hAfter, rfl⟩ := rest
      have keep := disclose_unchanged (blindReply params row) _ (_, after) hAfter
      exact keep

private theorem hash_coverage (g : BlindCore.Table Address) (params : BlindParameters)
    (q : Query) (s : BlindState) : CoverageRun g params s (blindHash params q s) := by
  classical
  by_cases empty : s.remaining = 0
  · rw [show blindHash params q s = pure (none, s) by simp [blindHash, empty]]
    simpa only [CoverageRun, simulateQ_pure] using
      SecReuseRisk.CoverageCharge.pure (none : Option (BitVec 256)) s (coverageFee params)
        (fun s => s.covered = true)
  · refine coverage_of_step g params s (blindHash params q s) [q] ?_ ?_
    · intro z hz
      by_cases digest : tagOf q = 3
      · simp only [blindHash, empty, digest, if_true, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at hz
        obtain ⟨⟨_, _⟩, _, rfl⟩ := hz
        rfl
      · cases decoded : SecBlindGame.decodeGrind q <;>
          simp only [blindHash, empty, digest, decoded, if_false, mem_support_bind_iff,
            mem_support_pure_iff] at hz
        · obtain ⟨⟨_, _⟩, _, rfl⟩ := hz
          rfl
        · obtain ⟨_, _, rfl⟩ := hz
          rfl
    · intro clear
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        blindHash_coverage_charge g params q s clear

private theorem handler_coverage (g : BlindCore.Table Address) (params : BlindParameters)
    (q : (World + SigningSpec Images.submission.sizes).Domain) (s : BlindState) :
    CoverageRun g params s (blindHandler params q s) := by
  rcases q with ((coin | query) | msg)
  · apply coverage_of_unchanged
    intro z hz
    simp only [blindHandler, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl⟩
  · exact hash_coverage g params query s
  · exact coverage_of_unchanged g params s _ (sign_unchanged params msg s)

private theorem run_coverage {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) (s : BlindState) :
    CoverageRun g params s (blindRun params p s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simpa only [CoverageRun, blindRun, construct_pure, simulateQ_pure] using
      SecReuseRisk.CoverageCharge.pure (some x) s (coverageFee params) (fun s => s.covered = true)
  | query_bind q k ih =>
    unfold CoverageRun
    simp only [blindRun, construct_query_bind, simulateQ_bind]
    refine SecReuseRisk.CoverageCharge.bind _ _ _ _ _ (handler_coverage g params q s) ?_
    rintro ⟨_ | v, after⟩ _
    · simpa only [simulateQ_pure] using SecReuseRisk.CoverageCharge.pure
        (none : Option α) after (coverageFee params) (fun s => s.covered = true)
    · exact ih v after

/-- Conditional on the full signing tape, the blind experiment pays for
    reuse with its own adaptive trace, through final verification. -/
theorem blindExperiment_coverage (g : BlindCore.Table Address) (a : V1Adversary)
    (params : BlindParameters) (tape : List SecAdvance.Row) (Q : Nat) :
    let p := simulateQ (BlindCore.answer g) (blindExperiment a params tape Q)
    Pr[fun z => z.2.covered = true | p] ≤ expectedValue p (fun z => coverageFee params z.2) := by
  classical
  let s := initialBlind tape Q
  have hs : s.covered = false := by simp [s, initialBlind]
  have hfee : coverageFee params s = 0 := by simp [s, initialBlind, coverageFee]
  suffices covers : CoverageRun g params s (blindExperiment a params tape Q) by
    simpa only [hs, Bool.false_eq_true, not_false_eq_true, hfee, add_zero] using covers.bound (by simp [hs])
  by_cases hQ : Q < 342783
  · simpa only [CoverageRun, blindExperiment, hQ, if_true, simulateQ_pure] using
      SecReuseRisk.CoverageCharge.pure false s (coverageFee params) (fun s => s.covered = true)
  · unfold CoverageRun
    simp only [blindExperiment, hQ, if_false, simulateQ_bind]
    refine SecReuseRisk.CoverageCharge.bind _ _ _ _ _
      (coverage_of_unchanged g params s _ (disclose_unchanged SecBlindGame.keygenReceipt s)) ?_
    intro x _
    refine SecReuseRisk.CoverageCharge.bind _ _ _ _ _ (run_coverage g params (a x.1) x.2) ?_
    rintro ⟨_ | (_ | f), after⟩ _
    · simp [SecReuseRisk.CoverageCharge.pure]
    · simp [SecReuseRisk.CoverageCharge.pure]
    · simp only [simulateQ_bind]
      refine SecReuseRisk.CoverageCharge.bind _ _ _ _ _ (run_coverage g params _ after) ?_
      intro checked _
      simpa only [simulateQ_pure] using SecReuseRisk.CoverageCharge.pure
        (checked.1.getD false && decide (¬ checked.2.log.Contains f.message f.signature))
        checked.2 (coverageFee params) (fun s => s.covered = true)

section MemoizedResidual

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

open OracleSpec
open SecBlindMemo (ResidualCache Tracks Remembers tracks_bind tracks_pure tracks_mono)

private theorem tracks_coins {α : Type} (p : ProbComp α) (c : ResidualCache)
    (post : α → ResidualCache → Prop) (h : ∀ x, post x c) : Tracks (coins p) post c := by
  induction p using OracleComp.inductionOn with
  | pure a => exact (tracks_pure a post c).mpr (h a)
  | query_bind q tail ih =>
    simp only [coins, simulateQ_query_bind, Tracks]
    exact fun x => ih x

private def RememberState {α : Type} (x : α × BlindState) (c : ResidualCache) : Prop :=
  Remembers c x.2.circuit.cache

private theorem runTracks_bind {α β : Type} (p : BlindProgram (α × BlindState))
    (k : α × BlindState → BlindProgram (β × BlindState))
    (c : ResidualCache) (step : Tracks p RememberState c)
    (tail : ∀ x c', RememberState x c' → Tracks (k x) RememberState c') :
    Tracks (p >>= k) RememberState c := by
  exact (tracks_bind _ _ _ _).mpr (tracks_mono _ _ _ c tail step)

private theorem runTracks_pure {α : Type} (x : α) (s : BlindState)
    (c : ResidualCache) (h : Remembers c s.circuit.cache) :
    Tracks (pure (x, s) : BlindProgram (α × BlindState)) RememberState c :=
  (tracks_pure _ _ _).mpr h

private theorem runTracks_disclose {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : BlindState) (c : ResidualCache) (h : Remembers c s.circuit.cache) :
    Tracks (disclose p s) RememberState c := by
  unfold disclose
  apply (tracks_bind _ _ _ _).mpr
  apply tracks_mono _ _ _ c _ (SecBlindMemo.receipt_tracks p s.circuit c)
  intro x c' hx
  rw [tracks_pure]
  change Remembers c' x.2.cache
  rwa [hx.1, hx.2]

private theorem blindHash_tracks (params : BlindParameters) (q : Query) (s : BlindState)
    (c : ResidualCache) (h : Remembers c s.circuit.cache) :
    Tracks (blindHash params q s) RememberState c := by
  classical
  by_cases empty : s.remaining = 0
  · simp only [blindHash, empty, if_true, tracks_pure]
    exact h
  · by_cases tag : tagOf q = 3
    · simp only [blindHash, empty, if_false, tag, if_true, tracks_bind]
      apply tracks_coins
      intro x
      simp only [tracks_pure]
      exact h
    · cases gd : SecBlindGame.decodeGrind q with
      | none =>
        simp only [blindHash, empty, if_false, tag, gd, tracks_bind]
        apply tracks_mono _ _ _ _ _ (SecBlindMemo.request_tracks _ params.high q s.circuit c h)
        intro x c' hx
        rw [tracks_pure]
        exact hx
      | some input =>
        simp only [blindHash, empty, if_false, tag, gd, tracks_bind]
        apply tracks_mono _ _ _ _ _ (SecBlindMemo.grind_tracks params.grinds q input s.circuit c h)
        intro x c' hx
        rw [tracks_pure]
        exact hx

private theorem blindSign_tracks (params : BlindParameters) (m : Message) (s : BlindState)
    (c : ResidualCache) (h : Remembers c s.circuit.cache) :
    Tracks (blindSign params m s) RememberState c := by
  classical
  by_cases lifetime : s.log.length ≥ LIFETIME
  · simp only [blindSign, lifetime, if_true, tracks_pure]
    exact h
  · simp only [blindSign, lifetime, if_false, tracks_bind]
    apply tracks_coins
    rintro ⟨row, digests, tape⟩
    by_cases exceeds : 1474554 + signingCost params (Spec.parseDigest row.2).1 > s.remaining
    · simp only [finishSign, exceeds, if_true, tracks_pure]
      exact h
    · simp only [finishSign, exceeds, if_false]
      let cost := 1474554 + signingCost params (Spec.parseDigest row.2).1
      let advanced := s.advanced || decide (s.digests.signed m = none ∧ SecAdvance.advance s.digests m row)
      let charged := {s with digests, tape, remaining := s.remaining - cost, advanced}
      apply runTracks_bind _ _ c (runTracks_disclose (blindReply params row) charged c h)
      intro x c' hx
      exact runTracks_pure _ _ c' hx

private theorem blindRun_tracks {α : Type} (params : BlindParameters) (p : OracleComp (World + SigningSpec Images.submission.sizes) α)
    (s : BlindState) (c : ResidualCache) (h : Remembers c s.circuit.cache) :
    Tracks (blindRun params p s) RememberState c := by
  induction p using OracleComp.inductionOn generalizing s c with
  | pure x =>
    simp only [blindRun, construct_pure]
    exact runTracks_pure _ s c h
  | query_bind q tail ih =>
    simp only [blindRun, construct_query_bind]
    have first : Tracks (blindHandler params q s) RememberState c := by
      cases q with
      | inr m => exact blindSign_tracks params m s c h
      | inl w =>
        cases w with
        | inr q => exact blindHash_tracks params q s c h
        | inl n =>
          simp only [blindHandler, map_eq_pure_bind, tracks_bind]
          change Tracks (coins (query (spec := unifSpec) n))
            (fun v c' => Tracks (pure (some v, s) : BlindProgram _) RememberState c') c
          exact tracks_coins _ c _ (fun v => runTracks_pure (some v) s c h)
    apply runTracks_bind _ _ _ first
    rintro ⟨_ | x, state⟩ c' hx
    · exact runTracks_pure _ state c' hx
    · exact ih x state c' hx

private theorem blindExperiment_fresh (a : V1Adversary) (params : BlindParameters)
    (tape : List SecAdvance.Row) (Q : Nat) :
    SecBlindMemo.FreshReads (blindExperiment a params tape Q) ∅ := by
  apply tracks_mono _ RememberState _ ∅ (fun _ _ _ => True.intro)
  let start := initialBlind tape Q
  have empty : Remembers ∅ start.circuit.cache := fun _ _ => rfl
  by_cases small : Q < 342783
  · simp only [blindExperiment, small, if_true]
    exact runTracks_pure _ start ∅ empty
  · simp only [blindExperiment, small, if_false]
    apply runTracks_bind _ _ ∅ (runTracks_disclose SecBlindGame.keygenReceipt start ∅ empty)
    rintro ⟨pk, s⟩ c hc
    apply runTracks_bind _ _ c (blindRun_tracks params (a pk) s c hc)
    rintro ⟨_ | (_ | forgery), st⟩ c' hst
    · exact runTracks_pure _ st c' hst
    · exact runTracks_pure _ st c' hst
    · apply runTracks_bind _ _ c' (blindRun_tracks params _ st c' hst)
      rintro ⟨verified, after⟩ c'' hend
      exact runTracks_pure _ after c'' hend

/-- The actual blind game never repeats a residual read, so its monitored
    law agrees with the eagerly sampled residual table. -/
theorem blindExperiment_eager (a : V1Adversary) (params : BlindParameters)
    (g : BlindCore.Table SecBlindGame.Address) (tape : List SecAdvance.Row) (Q : Nat)
    (queries : Finset Query)
    (covers : SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor g)
      (blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ queries) :
    𝒮[(simulateQ (BlindCore.monitor g) (blindExperiment a params tape Q)).run (fun _ => none, false)] =
      𝒮[($ᵗ (queries → BitVec 256)) >>= fun draws =>
        (simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ draws))
          (blindExperiment a params tape Q)).run (fun _ => none, false)] :=
  SecBlindMemo.eager g _ _ (blindExperiment_fresh a params tape Q) queries covers

/-- One finite residual table covers every draw of the blind experiment's
    label and grind tables on a fixed signing tape. -/
theorem blindExperiment_residual_footprint (a : V1Adversary) (tape : List SecAdvance.Row)
    (Q : Nat) :
    ∃ queries : Finset Query, ∀ (high g : BlindCore.Table Address)
      (grinds : Address → BitVec 16 → BitVec 256),
      let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor g)
        (blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ queries := by
  let draws : ProbComp (BlindCore.Table Address × BlindCore.Table Address ×
      (Address → BitVec 16 → BitVec 256)) := $ᵗ _
  let rest (tables : BlindCore.Table Address × BlindCore.Table Address ×
      (Address → BitVec 16 → BitVec 256)) := (simulateQ (SecBlindMemo.worldMonitor tables.2.1)
      (blindExperiment a ⟨tables.1, fun pos => SecFinalTransfer.selectPrefix (tables.2.2 pos),
        SecCoverage.history tape⟩ tape Q)).run (fun _ => none, false)
  refine ⟨SecTransfer.footprint ((liftM draws : OracleComp World _) >>= rest), ?_⟩
  intro high g grinds
  exact SecTransfer.footprint_after_coins draws rest (high, g, grinds) (by simp [draws])

end MemoizedResidual

private def ClearDigestCache (params : BlindParameters) (s : BlindState) : Prop :=
  s.covered = false → SecCoverage.GoodCache params.history s.digests

private theorem disclose_digest_cache {α : Type} {params : BlindParameters} (g : BlindCore.Table Address)
    (p : OracleComp SecBlindGame.ReceiptSpec α) (s : BlindState) (good : ClearDigestCache params s)
    (z : α × BlindState) (hz : z ∈ support (simulateQ (BlindCore.answer g) (disclose p s))) :
    ClearDigestCache params z.2 := by
  have h := BlindCore.answer_support g (disclose p s) hz
  simp only [disclose, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨⟨_, _⟩, _, rfl⟩ := h
  exact good

private theorem handler_digest_cache (g : BlindCore.Table Address) (params : BlindParameters)
    (q : (World + SigningSpec Images.submission.sizes).Domain) (s : BlindState)
    (good : ClearDigestCache params s)
    (z : Option ((World + SigningSpec Images.submission.sizes).Range q) × BlindState)
    (hz : z ∈ support (simulateQ (BlindCore.answer g) (blindHandler params q s))) :
    ClearDigestCache params z.2 := by
  classical
  rcases q with ((coin | q) | m)
  · have h := BlindCore.answer_support g (blindHandler params (.inl (.inl coin)) s) hz
    simp only [blindHandler, support_map] at h
    obtain ⟨_, _, rfl⟩ := h
    exact good
  · by_cases empty : s.remaining = 0
    · simp only [blindHandler, blindHash, empty, if_true, simulateQ_pure, mem_support_pure_iff] at hz
      subst z
      exact good
    · by_cases digest : tagOf q = 3
      · simp only [blindHandler, blindHash, empty, digest, if_true, if_false, simulateQ_bind,
          coins_answer, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨⟨x, d⟩, run, rfl⟩ := hz
        intro clear
        have marks := Bool.or_eq_false_iff.mp clear
        have step : (x, d, s.tape) ∈ support (SecCoverage.step (.inl (.inr q)) (s.digests, s.tape)) := by
          rw [SecCoverage.step, support_map]
          exact ⟨(x, d), run, rfl⟩
        exact SecCoverage.step_goodCache params.history (s.digests, s.tape) (good marks.1)
          (.inl (.inr q)) (x, d, s.tape) step (fun hit => of_decide_eq_false marks.2 ⟨hit.2.1, hit.2.2⟩)
      · have h := BlindCore.answer_support g (blindHandler params (.inl (.inr q)) s) hz
        cases decode : SecBlindGame.decodeGrind q <;>
          simp only [blindHandler, blindHash, empty, digest, decode, if_false, mem_support_bind_iff,
            mem_support_pure_iff] at h
        · obtain ⟨⟨_, _⟩, _, rfl⟩ := h
          exact good
        · obtain ⟨_, _, rfl⟩ := h
          exact good
  · by_cases lifetime : s.log.length ≥ LIFETIME
    · simp only [blindHandler, blindSign, lifetime, if_true, simulateQ_pure, mem_support_pure_iff] at hz
      subst z
      exact good
    · simp only [blindHandler, blindSign, lifetime, if_false, simulateQ_bind, coins_answer,
        mem_support_bind_iff] at hz
      obtain ⟨⟨row, digests, tape⟩, run, rest⟩ := hz
      let advanced := s.advanced || decide (s.digests.signed m = none ∧ SecAdvance.advance s.digests m row)
      let next := {s with digests, tape, advanced}
      have maintained : ClearDigestCache params next := fun clear =>
        SecCoverage.step_goodCache params.history (s.digests, s.tape) (good clear) (.inr m)
          (row, digests, tape) run (fun hit => hit)
      change z ∈ support (simulateQ (BlindCore.answer g) (finishSign params m row next)) at rest
      by_cases exceeds : 1474554 + signingCost params (Spec.parseDigest row.2).1 > next.remaining
      · simp only [finishSign, exceeds, if_true, simulateQ_pure, mem_support_pure_iff] at rest
        subst z
        exact maintained
      · simp only [finishSign, exceeds, if_false, simulateQ_bind, mem_support_bind_iff, simulateQ_pure,
          mem_support_pure_iff] at rest
        obtain ⟨⟨sig, after⟩, ha, rfl⟩ := rest
        let charged := {next with remaining :=
          next.remaining - (1474554 + signingCost params (Spec.parseDigest row.2).1)}
        have goodCharged : ClearDigestCache params charged := maintained
        exact disclose_digest_cache g _ charged goodCharged (sig, after) ha

private theorem run_digest_cache {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) (s : BlindState)
    (good : ClearDigestCache params s) (z : Option α × BlindState)
    (hz : z ∈ support (simulateQ (BlindCore.answer g) (blindRun params p s))) :
    ClearDigestCache params z.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, simulateQ_pure, mem_support_pure_iff] at hz
    subst z
    exact good
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, simulateQ_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨_ | v, st⟩, head, tail⟩ := hz
    · simp only [simulateQ_pure, mem_support_pure_iff] at tail
      subst z
      exact handler_digest_cache g params q s good _ head
    · exact ih v st (handler_digest_cache g params q s good _ head) tail

/-- On a clear coverage trace, each cached covered digest was installed by
    signing, including after the final verification queries. -/
theorem blindExperiment_digest_cache (g : BlindCore.Table Address) (a : V1Adversary)
    (params : BlindParameters) (tape : List SecAdvance.Row) (Q : Nat) (z : Bool × BlindState)
    (hz : z ∈ support (simulateQ (BlindCore.answer g) (blindExperiment a params tape Q)))
    (clear : z.2.covered = false) : SecCoverage.GoodCache params.history z.2.digests := by
  let start := initialBlind tape Q
  have init : ClearDigestCache params start := fun _ => by
    simpa only [start, initialBlind] using SecCoverage.initial_goodCache params.history
  suffices ClearDigestCache params z.2 from this clear
  by_cases small : Q < 342783
  · simp only [blindExperiment, small, if_true, simulateQ_pure, mem_support_pure_iff] at hz
    subst z
    exact init
  · simp only [blindExperiment, small, if_false, simulateQ_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨pk, st⟩, hp, ⟨_ | (_ | f), after⟩, ha, tail⟩ := hz
    all_goals
      have maintained := run_digest_cache g params (a pk) st
        (disclose_digest_cache g _ start init (pk, st) hp) _ ha
    · simp only [simulateQ_pure, mem_support_pure_iff] at tail
      subst z
      exact maintained
    · simp only [simulateQ_pure, mem_support_pure_iff] at tail
      subst z
      exact maintained
    · simp only [simulateQ_bind, mem_support_bind_iff, simulateQ_pure, mem_support_pure_iff] at tail
      obtain ⟨⟨_, _⟩, hv, rfl⟩ := tail
      exact run_digest_cache g params _ after maintained _ hv

private theorem fixedMonitor_support {α : Type} (g : BlindCore.Table SecBlindGame.Address)
    (residual : Hash) (p : BlindProgram α) (s : BlindCore.Record SecBlindGame.Address × Bool)
    (z : α × (BlindCore.Record SecBlindGame.Address × Bool))
    (hz : z ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) p).run s)) :
    z ∈ support ((simulateQ (BlindCore.monitor g) p).run s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simpa only [simulateQ_pure, StateT.run_pure] using hz
  | query_bind q tail ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz ⊢
    obtain ⟨step, hs, hz⟩ := hz
    refine ⟨step, ?_, ih step.1 step.2 hz⟩
    rcases q with (w | access) | ⟨r, target⟩
    · cases w with
      | inl n => exact hs
      | inr r =>
        change step ∈ support (pure (residual r, s) : ProbComp _) at hs
        rw [mem_support_pure_iff] at hs
        subst step
        change (residual r, s) ∈ support ((fun y : BitVec 256 => (y, s)) <$> ($ᵗ BitVec 256))
        rw [support_map]
        exact ⟨residual r, by simp, rfl⟩
    · exact hs
    · let test (y : BitVec 256) := (y, s.1, s.2 || decide (y.extractLsb' 0 128 = target.elim g id))
      change step ∈ support (pure (test (residual r)) : ProbComp _) at hs
      rw [mem_support_pure_iff] at hs
      subst step
      change test (residual r) ∈ support (test <$> ($ᵗ BitVec 256))
      rw [support_map]
      exact ⟨residual r, by simp, rfl⟩

theorem blindExperiment_fixed_clear_cache (a : V1Adversary) (params : BlindParameters)
    (g : BlindCore.Table SecBlindGame.Address) (residual : Hash) (tape : List SecAdvance.Row) (Q : Nat)
    (x : (Bool × BlindState) × (BlindCore.Record SecBlindGame.Address × Bool))
    (run : x ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) (blindExperiment a params tape Q)).run
      (fun _ => none, false))) (clear : x.1.2.covered = false) :
    SecCoverage.GoodCache params.history x.1.2.digests := by
  let p := blindExperiment a params tape Q
  have seen : x.1 ∈ support (Prod.fst <$> (simulateQ (BlindCore.monitor g) p).run (fun _ => none, false)) := by
    rw [support_map]
    exact ⟨x, fixedMonitor_support g residual p _ x run, rfl⟩
  rw [BlindCore.monitor_projection] at seen
  exact blindExperiment_digest_cache g a params tape Q x.1 seen clear

abbrev MonitoredOutput := ((Bool × BlindState) × (BlindCore.Record Address × Bool)) × SecretKey

noncomputable def monitored (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    ProbComp ((Bool × BlindState) × (BlindCore.Record Address × Bool)) := do
  let high ← $ᵗ BlindCore.Table Address
  let grind ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let g ← $ᵗ BlindCore.Table Address
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
    SecCoverage.history tape⟩
  (simulateQ (BlindCore.monitor g) (blindExperiment a params tape Q)).run (fun _ => none, false)

/-- The binding flags are silent and the independent secret key is used only
    to classify PRF requests on the completed blind trace. -/
noncomputable def blindLaw (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    ProbComp MonitoredOutput :=
  monitored a Q tape >>= fun out => (fun key => (out, key)) <$> ($ᵗ SecretKey)

/-- The planted experiment and blind law can draw the same private seed,
    public response, and grind tables. -/
noncomputable def blindLawWithPlantedLabels (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    ProbComp MonitoredOutput := do
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
  let rows ← $ᵗ SecPlanting.Words Address
  let grinds ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let g := SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride seeds) rows
  let params : BlindParameters := ⟨SecFinalTransfer.highLabels rows,
    fun pos => SecFinalTransfer.selectPrefix (grinds pos), SecCoverage.history tape⟩
  let out ← (simulateQ (BlindCore.monitor g) (blindExperiment a params tape Q)).run (fun _ => none, false)
  return (out, sk)

set_option maxRecDepth 8192 in
theorem blindLaw_planted_labels (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    𝒮[blindLawWithPlantedLabels a Q tape] = 𝒮[blindLaw a Q tape] := by
  let run (sk : SecretKey) (high g : BlindCore.Table Address)
      (grind : Address → BitVec 16 → BitVec 256) : ProbComp MonitoredOutput :=
    let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
      SecCoverage.history tape⟩
    (fun z => (z, sk)) <$> (simulateQ (BlindCore.monitor g) (blindExperiment a params tape Q)).run
      (fun _ => none, false)
  let draws := (do
    let high ← $ᵗ BlindCore.Table Address
    let grind ← $ᵗ (Address → BitVec 16 → BitVec 256)
    let g ← $ᵗ BlindCore.Table Address
    let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
      SecCoverage.history tape⟩
    (simulateQ (BlindCore.monitor g) (blindExperiment a params tape Q)).run (fun _ => none, false))
  let reordered : ProbComp MonitoredOutput := do
    let key ← $ᵗ SecretKey
    let high ← $ᵗ BlindCore.Table Address
    let grind ← $ᵗ (Address → BitVec 16 → BitVec 256)
    let g ← $ᵗ BlindCore.Table Address
    run key high g grind
  trans 𝒮[reordered]
  · unfold blindLawWithPlantedLabels
    dsimp only [reordered]
    apply evalSPMF_bind_congr' _
    intro sk
    let pair := (do
      let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
      let rows ← $ᵗ SecPlanting.Words Address
      pure (SecFinalTransfer.highLabels rows, SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride seeds) rows))
    let tail (t : BlindCore.Table Address × BlindCore.Table Address) :=
      ($ᵗ (Address → BitVec 16 → BitVec 256)) >>= fun grind => run sk t.1 t.2 grind
    have law : 𝒮[pair >>= tail] =
        𝒮[($ᵗ (BlindCore.Table Address × BlindCore.Table Address)) >>= tail] := by
      have h := congrArg (fun law => law >>= fun t => 𝒮[tail t]) SecFinalTransfer.label_tables_uniform
      simpa only [← evalSPMF_bind] using h
    trans 𝒮[pair >>= tail]
    · simp only [pair, tail, bind_assoc, pure_bind, run, map_eq_pure_bind]
    · rw [law, evalSPMF_bind, SecPlanting.Circuit.uniform_product, ← evalSPMF_bind]
      simp only [bind_assoc, pure_bind]
      apply evalSPMF_bind_congr' _
      intro high
      exact evalSPMF_bind_bind_swap _ _ _
  · rw [blindLaw, show monitored a Q tape = draws from rfl]
    simpa only [reordered, draws, run, map_eq_pure_bind, bind_assoc] using
      (evalSPMF_bind_bind_swap ($ᵗ SecretKey) draws (fun sk out => pure (out, sk)))

noncomputable def blindLawPlantedEager (queries : Finset Query) (a : V1Adversary) (Q : Nat)
    (tape : List SecAdvance.Row) : ProbComp MonitoredOutput := do
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
  let rows ← $ᵗ SecPlanting.Words Address
  let grinds ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let base ← $ᵗ SecPlanting.Words queries
  let g := SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride seeds) rows
  let params : BlindParameters := ⟨SecFinalTransfer.highLabels rows,
    fun pos => SecFinalTransfer.selectPrefix (grinds pos), SecCoverage.history tape⟩
  let monitor := BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ base)
  let out ← (simulateQ monitor (blindExperiment a params tape Q)).run (fun _ => none, false)
  return (out, sk)

/-- Eager residual sampling and planting the label tables describe the same
    binding and coverage observations as the original blind law. -/
theorem blindLaw_planted_eager (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row)
    (queries : Finset Query) (covers : ∀ (high g : BlindCore.Table Address)
      (grinds : Address → BitVec 16 → BitVec 256),
      let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor g)
        (blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ queries) :
    𝒮[blindLaw a Q tape] = 𝒮[blindLawPlantedEager queries a Q tape] := by
  refine (blindLaw_planted_labels a Q tape).symm.trans ?_
  unfold blindLawWithPlantedLabels blindLawPlantedEager
  apply evalSPMF_bind_congr' _
  intro sk
  apply evalSPMF_bind_congr' _
  intro seeds
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro grinds
  let g := SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride seeds) rows
  let high := SecFinalTransfer.highLabels rows
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
    SecCoverage.history tape⟩
  have align := blindExperiment_eager a params g tape Q queries (covers high g grinds)
  have key := congrArg (fun law => (fun out => (out, sk)) <$> law) align
  rw [← evalSPMF_map, ← evalSPMF_map] at key
  simpa only [map_eq_pure_bind, bind_assoc] using key

def monitoredTrace (z : MonitoredOutput) : List Query := z.1.1.2.trace

theorem blindLaw_trace (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row)
    (z : MonitoredOutput) (hz : z ∈ support (blindLaw a Q tape)) :
    (monitoredTrace z).length ≤ Q - 342783 := by
  rw [blindLaw, mem_support_bind_iff] at hz
  obtain ⟨out, hout, hkey⟩ := hz
  rw [support_map] at hkey
  obtain ⟨_, _, rfl⟩ := hkey
  simp only [monitored, mem_support_bind_iff] at hout
  obtain ⟨high, _, grinds, _, g, _, hrun⟩ := hout
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
    SecCoverage.history tape⟩
  let p := blindExperiment a params tape Q
  have seen : out.1 ∈ support (simulateQ (BlindCore.answer g) p) := by
    rw [← BlindCore.monitor_projection g p (fun _ => none, false), support_map]
    exact ⟨out, hrun, rfl⟩
  exact blindExperiment_public_budget a params tape Q out.1 (BlindCore.answer_support g p seen)

theorem blindLaw_key (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    Pr[fun z => ∃ q ∈ monitoredTrace z, SecretRequest z.2 q | blindLaw a Q tape] ≤
      expectedValue (blindLaw a Q tape) (fun z => ((monitoredTrace z).map keyRate).sum) := by
  have h := key_trace_bound (monitored a Q tape) (fun z => z.1.2.trace)
  rw [blindLaw, SecCoverage.mean_bind]
  simpa only [monitoredTrace, map_eq_pure_bind,
    SecCoverage.mean_pure, SecCoverage.mean_bind, SecCoverage.mean_const] using h

theorem blindLaw_coverage (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    Pr[fun z => z.1.1.2.covered = true | blindLaw a Q tape] ≤
      expectedValue (blindLaw a Q tape)
        (fun z => ((monitoredTrace z).map (SecCoverage.rate (SecCoverage.history tape))).sum) := by
  classical
  have eraseKey : Pr[fun z => z.1.1.2.covered = true | blindLaw a Q tape] =
      Pr[fun z => z.1.2.covered = true | monitored a Q tape] := by
    rw [blindLaw, probEvent_bind_eq_expectedValue,
      ← SecCoverage.mean_indicator (monitored a Q tape) (fun z => z.1.2.covered = true)]
    apply congrArg (expectedValue (monitored a Q tape))
    funext z
    rw [probEvent_map]
    by_cases h : z.1.2.covered = true <;> simp [Function.comp_def, h]
  rw [eraseKey, blindLaw, SecCoverage.mean_bind]
  simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure, SecCoverage.mean_const,
    monitoredTrace]
  simp only [monitored, probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
  apply expectedValue_mono
  intro high
  apply expectedValue_mono
  intro grind
  apply expectedValue_mono
  intro g
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
    SecCoverage.history tape⟩
  let p := blindExperiment a params tape Q
  let run := (simulateQ (BlindCore.monitor g) p).run (fun _ => none, false)
  have proj := BlindCore.monitor_projection g p (fun _ => none, false)
  change Pr[fun z => z.1.2.covered = true | run] ≤ expectedValue run (fun z => coverageFee params z.1.2)
  calc
    _ = Pr[fun z => z.2.covered = true | Prod.fst <$> run] := by rw [probEvent_map]; rfl
    _ ≤ expectedValue (Prod.fst <$> run) (fun z => coverageFee params z.2) := by
      rw [show Prod.fst <$> run = _ from proj]
      exact blindExperiment_coverage g a params tape Q
    _ = _ := by simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure]

section Binding

open BlindCore (billed billed_bind billed_pure billed_map invoice)
open SecCoverage (mean_bind mean_pure mean_const)

private noncomputable def bindingFee (s : BlindState) : ENNReal :=
  (s.trace.map bindingRate).sum

private def BindingRun {α : Type} (g : BlindCore.Table Address) (s : BlindState)
    (p : BlindProgram (α × BlindState)) : Prop :=
  expectedValue (billed g p) invoice + bindingFee s ≤
    expectedValue (billed g p) (fun z => bindingFee z.1.2)

private theorem binding_pure {α : Type} (g : BlindCore.Table Address) (s : BlindState) (x : α) :
    BindingRun g s (pure (x, s)) := by
  simp only [BindingRun, billed_pure, mean_pure, invoice, Nat.cast_zero, zero_mul, zero_add]
  exact le_rfl

private theorem binding_bind {α β : Type} (g : BlindCore.Table Address) (s : BlindState)
    (p : BlindProgram (α × BlindState)) (k : α × BlindState → BlindProgram (β × BlindState))
    (head : BindingRun g s p)
    (tail : ∀ z ∈ support (billed g p), BindingRun g z.1.2 (k z.1)) :
    BindingRun g s (p >>= k) := by
  simp only [BindingRun, billed_bind, mean_bind, map_eq_pure_bind, mean_pure]
  have cost (x : (α × BlindState) × Nat) (z : (β × BlindState) × Nat) :
      invoice (z.1, z.2 + x.2) = invoice z + invoice x := by
    simp only [invoice, Nat.cast_add, add_mul]
  simp only [cost, expectedValue_add, mean_const]
  calc
    _ = expectedValue (billed g p) (fun x => expectedValue (billed g (k x.1)) invoice) +
        (expectedValue (billed g p) invoice + bindingFee s) := by rw [add_assoc]
    _ ≤ expectedValue (billed g p) (fun x => expectedValue (billed g (k x.1)) invoice) +
        expectedValue (billed g p) (fun x => bindingFee x.1.2) := add_le_add le_rfl head
    _ ≤ _ := by
      rw [← expectedValue_add]
      exact expectedValue_mono_of_support tail

private theorem binding_step {α : Type} (g : BlindCore.Table Address) (s : BlindState)
    (p : BlindProgram (α × BlindState)) (calls : List Query)
    (trace : ∀ z ∈ support p, z.2.trace = calls ++ s.trace)
    (cost : expectedValue (billed g p) invoice ≤ (calls.map bindingRate).sum) :
    BindingRun g s p := by
  have fee (z : (α × BlindState) × Nat) (hz : z ∈ support (billed g p)) :
      bindingFee z.1.2 = (calls.map bindingRate).sum + bindingFee s := by
    have h : z.1 ∈ support (simulateQ (BlindCore.answer g) p) := by
      rw [← BlindCore.billed_projection, support_map]
      exact ⟨z, hz, rfl⟩
    rw [bindingFee, trace _ (BlindCore.answer_support g p h), List.map_append, List.sum_append]
    rfl
  unfold BindingRun
  rw [expectedValue_congr_of_support fee, mean_const]
  exact add_le_add cost le_rfl

private theorem coins_billed {α : Type} (g : BlindCore.Table Address) (p : ProbComp α) :
    billed g (coins p) = (fun x => (x, 0)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [coins, billed_pure]
  | query_bind q k ih =>
    simp only [coins, simulateQ_bind, simulateQ_spec_query, billed, construct_query_bind,
      BlindCore.observe, map_bind]
    exact bind_congr fun x => ih x

private theorem invoice_map {α β : Type} (g : BlindCore.Table Address)
    (p : BlindProgram α) (f : α → β) :
    expectedValue (billed g (p >>= fun x => pure (f x))) invoice =
      expectedValue (billed g p) invoice := by
  rw [← map_eq_pure_bind, billed_map, map_eq_pure_bind, mean_bind]
  exact congrArg (expectedValue (billed g p)) (funext fun z => mean_pure _ _)

private theorem invoice_coins {α : Type} (g : BlindCore.Table Address) (p : ProbComp α) :
    expectedValue (billed g (coins p)) invoice = 0 := by
  rw [coins_billed, map_eq_pure_bind, mean_bind]
  simp only [mean_pure, invoice, Nat.cast_zero, zero_mul, mean_const]

private theorem billed_receipt_zero {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp SecBlindGame.ReceiptSpec α) (s : SecBlindGame.State Address)
    (z : (α × SecBlindGame.State Address) × Nat)
    (hz : z ∈ support (billed g ((simulateQ SecBlindGame.receiptOracle p).run s))) :
    z.2 = 0 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simpa only [simulateQ_pure, StateT.run_pure, billed_pure, mem_support_pure_iff] using
      congrArg Prod.snd (show z = ((x, s), 0) by simpa only [simulateQ_pure, StateT.run_pure,
        billed_pure, mem_support_pure_iff] using hz)
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind] at hz
    simp only [SecBlindGame.receiptOracle, StateT.run, SecBlindGame.disclose, bind_assoc,
      pure_bind, billed, construct_query_bind] at hz
    exact ih (g q) _ hz

private theorem disclose_binding {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp SecBlindGame.ReceiptSpec α) (s : BlindState) :
    BindingRun g s (disclose p s) := by
  apply binding_step g s _ []
  · intro z hz
    exact (disclose_unchanged p s z hz).1
  · unfold disclose
    rw [invoice_map]
    have zero (z) (hz : z ∈ support (billed g ((simulateQ SecBlindGame.receiptOracle p).run s.circuit))) :
        invoice z = 0 := by
      rw [invoice, billed_receipt_zero g p s.circuit z hz, Nat.cast_zero, zero_mul]
    rw [expectedValue_congr_of_support zero, mean_const]
    exact le_rfl

private theorem blindHash_recorded (params : BlindParameters) (q : Query) (s : BlindState)
    (h : s.remaining ≠ 0) (z : Option (BitVec 256) × BlindState)
    (hz : z ∈ support (blindHash params q s)) : z.2.trace = q :: s.trace := by
  by_cases digest : tagOf q = 3
  · simp only [blindHash, h, digest, if_true, if_false, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨⟨_, _⟩, _, rfl⟩ := hz
    rfl
  · cases hg : SecBlindGame.decodeGrind q <;>
      simp only [blindHash, h, digest, hg, if_false, mem_support_bind_iff, mem_support_pure_iff] at hz
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := hz
      rfl
    · obtain ⟨_, _, rfl⟩ := hz
      rfl

private theorem hash_binding (g : BlindCore.Table Address) (params : BlindParameters)
    (q : Query) (s : BlindState) : BindingRun g s (blindHash params q s) := by
  by_cases empty : s.remaining = 0
  · simpa only [blindHash, empty, if_true] using binding_pure g s (none : Option (BitVec 256))
  apply binding_step g s _ [q] (blindHash_recorded params q s empty)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases digest : tagOf q = 3
  · simp only [blindHash, empty, digest, if_true, if_false]
    rw [invoice_map, invoice_coins]
    exact zero_le
  · cases decoded : SecBlindGame.decodeGrind q with
    | none =>
      simp only [blindHash, empty, digest, decoded, if_false]
      rw [invoice_map]
      refine (expectedValue_mono_of_support (fun z hz => ?_)).trans_eq (mean_const _ _)
      have h := SecBlindGame.request_bill SecBlindGame.decodeFrame g params.high q s.circuit z hz
      by_cases tag : tagOf q = 0
      · rw [bindingRate, if_pos tag, invoice]
        have bound : z.2 ≤ 2 := h.trans (by split <;> decide)
        exact mul_le_mul' (by exact_mod_cast bound) le_rfl
      · have zero : z.2 ≤ 0 := by simpa [SecBlindGame.decodeFrame, tag] using h
        simp [bindingRate, invoice, tag, Nat.eq_zero_of_le_zero zero]
    | some input =>
      have tag : tagOf q = 0 := by
        by_contra ht
        simp [SecBlindGame.decodeGrind, ht] at decoded
      simp only [blindHash, empty, digest, decoded, if_false]
      rw [invoice_map, bindingRate, if_pos tag]
      exact SecBlindGame.grindRequest_bill g params.grinds q input s.circuit

private theorem sign_binding (g : BlindCore.Table Address) (params : BlindParameters)
    (msg : Message) (s : BlindState) : BindingRun g s (blindSign params msg s) := by
  classical
  by_cases lifetime : s.log.length ≥ LIFETIME
  · simpa only [blindSign, lifetime, if_true] using
      binding_pure g s (none : Option (Option (Bytes 4602)))
  simp only [blindSign, lifetime, if_false]
  let next (x : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row) : BlindState :=
    {s with digests := x.2.1, tape := x.2.2, advanced := s.advanced ||
      decide (s.digests.signed msg = none ∧ SecAdvance.advance s.digests msg x.1)}
  let p := (fun x => (x.1, next x)) <$> coins (SecAdvance.signFrom s.digests msg s.tape)
  have head : BindingRun g s p := by
    apply binding_step g s _ []
    · intro z hz
      simp only [p, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      rfl
    · dsimp only [p]
      rw [map_eq_pure_bind, invoice_map, invoice_coins]
      exact le_rfl
  let rest (x : SecAdvance.Row × BlindState) := finishSign params msg x.1 x.2
  have eq : (coins (SecAdvance.signFrom s.digests msg s.tape) >>= fun x =>
      rest (x.1, next x)) = (p >>= rest) := by simp only [p, bind_map_left]
  change BindingRun g s (coins (SecAdvance.signFrom s.digests msg s.tape) >>= fun x =>
    rest (x.1, next x))
  rw [eq]
  apply binding_bind g s p rest head
  rintro ⟨⟨row, st⟩, _⟩ _
  dsimp only [rest, finishSign]
  split
  · exact binding_pure g st _
  · have h := disclose_binding g (blindReply params row)
      {st with remaining := st.remaining - (1474554 + signingCost params (Spec.parseDigest row.2).1)}
    unfold BindingRun at h ⊢
    rw [invoice_map, ← map_eq_pure_bind, billed_map, map_eq_pure_bind, mean_bind]
    simp only [mean_pure]
    exact h

private theorem handler_binding (g : BlindCore.Table Address) (params : BlindParameters)
    (q : (World + SigningSpec Images.submission.sizes).Domain) (s : BlindState) :
    BindingRun g s (blindHandler params q s) := by
  rcases q with ((coin | query) | msg)
  · apply binding_step g s _ []
    · intro z hz
      simp only [blindHandler, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      rfl
    · change expectedValue (billed g ((fun x => (some x, s)) <$> coins (query (spec := unifSpec) coin))) invoice ≤ _
      rw [map_eq_pure_bind, invoice_map, invoice_coins]
      exact le_rfl
  · exact hash_binding g params query s
  · exact sign_binding g params msg s

private theorem run_binding {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) (s : BlindState) :
    BindingRun g s (blindRun params p s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => exact binding_pure g s (some x)
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind]
    apply binding_bind g s _ _ (handler_binding g params q s)
    rintro ⟨⟨_ | v, st⟩, _⟩ _
    · exact binding_pure g st (none : Option α)
    · exact ih v st

private theorem experiment_binding (g : BlindCore.Table Address) (a : V1Adversary)
    (params : BlindParameters) (tape : List SecAdvance.Row) (Q : Nat) :
    BindingRun g (initialBlind tape Q) (blindExperiment a params tape Q) := by
  classical
  let s := initialBlind tape Q
  by_cases hQ : Q < 342783
  · simpa only [blindExperiment, hQ, if_true] using binding_pure g s false
  · simp only [blindExperiment, hQ, if_false]
    apply binding_bind g s _ _ (disclose_binding g SecBlindGame.keygenReceipt s)
    rintro ⟨⟨pk, st⟩, _⟩ _
    apply binding_bind g st _ _ (run_binding g params (a pk) st)
    rintro ⟨⟨_ | (_ | f), after⟩, _⟩ _
    · exact binding_pure g after false
    · exact binding_pure g after false
    · apply binding_bind g after _ _ (run_binding g params _ after)
      rintro ⟨⟨accepted, st⟩, _⟩ _
      exact binding_pure g st _

private theorem monitored_binding (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    Pr[fun z => z.2.2 = true | monitored a Q tape] ≤
      expectedValue (monitored a Q tape) (fun z => bindingFee z.1.2) := by
  simp only [monitored, probEvent_bind_eq_expectedValue, mean_bind]
  apply expectedValue_mono
  intro high
  apply expectedValue_mono
  intro grind
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
    SecCoverage.history tape⟩
  let p := blindExperiment a params tape Q
  refine (by simpa only [probEvent_bind_eq_expectedValue] using BlindCore.from_empty p : _ ≤
      expectedValue (($ᵗ BlindCore.Table Address) >>= fun g => billed g p) invoice).trans ?_
  rw [mean_bind]
  apply expectedValue_mono
  intro g
  have h := experiment_binding g a params tape Q
  have zero : bindingFee (initialBlind tape Q) = 0 := by
    simp [bindingFee, initialBlind]
  simp only [BindingRun, zero, add_zero] at h
  refine h.trans_eq ?_
  have bill := BlindCore.billed_projection g p
  have monitor := BlindCore.monitor_projection g p (fun _ => none, false)
  have eq := congrArg (fun r => expectedValue r (fun z : Bool × BlindState => bindingFee z.2))
    (bill.trans monitor.symm)
  simpa only [map_eq_pure_bind, mean_bind, mean_pure] using eq

theorem blindLaw_binding_fixed (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    Pr[fun z => z.1.2.2 = true | blindLaw a Q tape] ≤
      expectedValue (blindLaw a Q tape) (fun z => ((monitoredTrace z).map bindingRate).sum) := by
  classical
  have erase : Pr[fun z => z.1.2.2 = true | blindLaw a Q tape] =
      Pr[fun z => z.2.2 = true | monitored a Q tape] := by
    rw [blindLaw, probEvent_bind_eq_expectedValue, ← SecCoverage.mean_indicator]
    apply congrArg (expectedValue (monitored a Q tape))
    funext z
    rw [probEvent_map]
    by_cases h : z.2.2 = true <;> simp [Function.comp_def, h]
  rw [erase, blindLaw, mean_bind]
  simpa only [map_eq_pure_bind, mean_bind, mean_pure, mean_const, monitoredTrace, bindingFee]
    using monitored_binding a Q tape

end Binding

section BlindAdvance

open SecCoverage (mean_bind mean_pure mean_const)

private abbrev AdvanceGhost := ENNReal × Bool
private abbrev AdvanceState := SecAdvance.State × AdvanceGhost × List SecAdvance.Row

private noncomputable def recordAdvance (q : SecAdvance.TapeSpec.Domain)
    (x : SecAdvance.TapeSpec.Range q) (s : SecAdvance.State) (ghost : AdvanceGhost) : AdvanceGhost := by
  classical
  exact (ghost.1 + ((SecCoverage.probes q).map advanceRate).sum,
    ghost.2 || decide (AdvanceMark s q x))

private abbrev AdvanceProgram := OracleComp SecAdvance.TapeSpec

private def advanceCoins {α : Type} (p : ProbComp α) : AdvanceProgram α :=
  simulateQ (fun n => SecAdvance.TapeSpec.query (.inl (.inl n))) p

private theorem run_advanceCoins {α : Type} (p : ProbComp α) (s : AdvanceState) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance) (advanceCoins p)).run s =
      (fun x => (x, s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [advanceCoins]
  | query_bind q k ih =>
    have lift : advanceCoins ((liftM (OracleSpec.query (spec := unifSpec) q) : ProbComp _) >>= k) =
        ((liftM (SecAdvance.TapeSpec.query (.inl (.inl q))) : AdvanceProgram _) >>=
          fun x => advanceCoins (k x)) := by
      simp only [advanceCoins, simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [lift, run_simulateQ_query_bind, map_bind]
    have step : (SecAdvance.trackedHandler recordAdvance (.inl (.inl q))).run s =
        (fun x => (x, s)) <$> query (spec := unifSpec) q := by
      rcases s with ⟨oracle, ghost, tape⟩
      simp [SecAdvance.trackedHandler, SecAdvance.ordinary, StateT.run, recordAdvance,
        SecCoverage.probes, AdvanceMark]
    rw [step, bind_map_left]
    exact bind_congr fun x => ih x

private def eraseAdvance (s : BlindState) : BlindState :=
  {s with digests := SecAdvance.initial, tape := [], trace := [], advanced := false, covered := false}

private noncomputable def packAdvance (s : BlindState) : AdvanceState :=
  (s.digests, ((s.trace.map advanceRate).sum, s.advanced), s.tape)

private noncomputable def advancePack {α : Type} (z : α × BlindState) :
    (α × BlindState) × AdvanceState :=
  ((z.1, eraseAdvance z.2), packAdvance z.2)

private noncomputable def advanceHandler (g : BlindCore.Table Address) (params : BlindParameters)
    : (q : (World + SigningSpec Images.submission.sizes).Domain) → BlindState →
      AdvanceProgram (Option ((World + SigningSpec Images.submission.sizes).Range q) × BlindState)
  | .inl (.inl n), s => (fun x => (some x, s)) <$> advanceCoins (query (spec := unifSpec) n)
  | .inl (.inr q), s => do
    if s.remaining = 0 then return (none, s)
    if tagOf q = 3 then
      let x ← SecAdvance.TapeSpec.query (.inl (.inr q))
      return (some x, {s with remaining := s.remaining - 1})
    else
      let z ← advanceCoins (simulateQ (BlindCore.answer g) (blindHash params q s))
      return (z.1, eraseAdvance z.2)
  | .inr m, s => do
    if s.log.length ≥ LIFETIME then return (none, s)
    let row ← SecAdvance.TapeSpec.query (.inr m)
    advanceCoins (simulateQ (BlindCore.answer g) (finishSign params m row s))

private theorem advance_disclose (g : BlindCore.Table Address) {α : Type}
    (p : OracleComp SecBlindGame.ReceiptSpec α) (s : BlindState) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance)
      (advanceCoins (simulateQ (BlindCore.answer g) (disclose p (eraseAdvance s))))).run (packAdvance s) =
        advancePack <$> simulateQ (BlindCore.answer g) (disclose p s) := by
  rw [run_advanceCoins]
  simp only [disclose, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rfl

private theorem advance_finish (g : BlindCore.Table Address) (params : BlindParameters)
    (m : Message) (row : SecAdvance.Row) (s : BlindState) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance)
      (advanceCoins (simulateQ (BlindCore.answer g) (finishSign params m row (eraseAdvance s))))).run
        (packAdvance s) = advancePack <$> simulateQ (BlindCore.answer g) (finishSign params m row s) := by
  by_cases budget : 1474554 + signingCost params (Spec.parseDigest row.2).1 > s.remaining
  · simp [finishSign, run_advanceCoins, eraseAdvance, budget, advancePack]
  · simp only [finishSign, run_advanceCoins, eraseAdvance, budget, if_false, disclose,
      simulateQ_bind, simulateQ_pure, map_bind, map_pure, bind_assoc, pure_bind]
    rfl

private theorem finishSign_history (params : BlindParameters) (history : List SecCoverage.Fields)
    (m : Message) (row : SecAdvance.Row) (s : BlindState) :
    finishSign {params with history} m row s = finishSign params m row s := by
  have cost (tree : BitVec 64) : signingCost {params with history} tree = signingCost params tree := by
    unfold signingCost
    apply congrArg signingCharges
    funext l
    simp only [signingGrindResult, signingGrind]
  have reply : blindReply {params with history} row = blindReply params row := by
    simp only [blindReply, signingGrind]
  simp only [finishSign, cost, reply]

private theorem advance_handler_agrees (g : BlindCore.Table Address) (params : BlindParameters)
    (history : List SecCoverage.Fields) (q : (World + SigningSpec Images.submission.sizes).Domain)
    (s : BlindState) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance) (advanceHandler g params q (eraseAdvance s))).run
        (packAdvance s) =
      advancePack <$> simulateQ (BlindCore.answer g) (blindHandler {params with history} q s) := by
  classical
  rcases q with ((n | q) | m)
  · simp [advanceHandler, blindHandler, run_advanceCoins, BlindCore.answer, BlindCore.observe, advancePack]
  · by_cases empty : s.remaining = 0
    · simp [advanceHandler, blindHandler, blindHash, eraseAdvance, empty, advancePack]
    · by_cases digest : tagOf q = 3
      · simp only [advanceHandler, blindHandler, blindHash, eraseAdvance, empty, digest, if_true, if_false]
        rw [run_simulateQ_query_bind]
        simp only [SecAdvance.trackedHandler, SecAdvance.ordinary, StateT.run, simulateQ_bind,
          simulateQ_pure, coins_answer, Functor.map_map, bind_map_left, map_bind, map_pure]
        apply bind_congr
        intro x
        simp only [packAdvance, recordAdvance, SecCoverage.probes, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, AdvanceMark, decide_false, Bool.or_false,
          advancePack, eraseAdvance, zero_add, add_comm]
        rfl
      · cases decoded : SecBlindGame.decodeGrind q <;>
          simp only [advanceHandler, blindHandler, blindHash, eraseAdvance, empty, digest, decoded, if_false,
            simulateQ_bind, simulateQ_pure, StateT.run_bind, run_advanceCoins,
            StateT.run_pure, map_bind, map_pure, bind_assoc, pure_bind]
        all_goals
          apply bind_congr
          intro x
          simp [advancePack, packAdvance, advanceRate, digest, eraseAdvance]
  · by_cases lifetime : s.log.length ≥ LIFETIME
    · simp [advanceHandler, blindHandler, blindSign, eraseAdvance, lifetime, advancePack]
    · simp only [advanceHandler, blindHandler, blindSign, eraseAdvance, lifetime, if_false]
      rw [run_simulateQ_query_bind]
      simp only [SecAdvance.trackedHandler, StateT.run, bind_map_left, simulateQ_bind, coins_answer, map_bind,
        finishSign_history]
      apply bind_congr
      intro x
      let advanced := s.advanced || decide (s.digests.signed m = none ∧ SecAdvance.advance s.digests m x.1)
      have finish := advance_finish g params m x.1 {s with digests := x.2.1, tape := x.2.2, advanced}
      by_cases hit : s.digests.signed m = none ∧ SecAdvance.advance s.digests m x.1 <;>
        simpa only [packAdvance, recordAdvance, SecCoverage.probes, List.map_nil, List.sum_nil, add_zero,
          AdvanceMark, eraseAdvance, StateT.run, advanced, hit, decide_true, decide_false] using finish

private noncomputable def advanceRun {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (p : OracleComp (World + SigningSpec Images.submission.sizes) α) :
    BlindState → AdvanceProgram (Option α × BlindState) :=
  OracleComp.construct (fun a s => pure (some a, s)) (fun q _ rec s => do
    let (x, s') ← advanceHandler g params q s
    match x with | none => pure (none, s') | some v => rec v s') p

private theorem advance_run_agrees {α : Type} (g : BlindCore.Table Address) (params : BlindParameters)
    (history : List SecCoverage.Fields) (p : OracleComp (World + SigningSpec Images.submission.sizes) α)
    (s : BlindState) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance) (advanceRun g params p (eraseAdvance s))).run
        (packAdvance s) =
      advancePack <$> simulateQ (BlindCore.answer g) (blindRun {params with history} p s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp [advanceRun, blindRun, advancePack]
  | query_bind q k ih =>
    simp only [advanceRun, blindRun, construct_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
    rw [advance_handler_agrees g params history, bind_map_left]
    apply bind_congr
    rintro ⟨_ | v, st⟩
    · simp [advancePack]
    · exact ih v st

private noncomputable def advanceExperiment (g : BlindCore.Table Address) (a : V1Adversary)
    (params : BlindParameters) (Q : Nat) : AdvanceProgram (Bool × BlindState) := by
  classical
  exact do
    let start := eraseAdvance (initialBlind [] Q)
    if Q < 342783 then return (false, start)
    let (pk, s) ← advanceCoins (simulateQ (BlindCore.answer g) (disclose SecBlindGame.keygenReceipt start))
    let (final, s) ← advanceRun g params (a pk) s
    let some (some f) := final | return (false, s)
    let verify : OracleComp (World + SigningSpec Images.submission.sizes) Bool :=
      liftM (liftM (SecBlindGame.verifyOracle f.message pk (Spec.decodeSig f.signature)) : OracleComp World Bool)
    let (accepted, s) ← advanceRun g params verify s
    return (accepted.getD false && decide (¬ s.log.Contains f.message f.signature), s)

private theorem advance_experiment_agrees (g : BlindCore.Table Address) (a : V1Adversary)
    (params : BlindParameters) (history : List SecCoverage.Fields) (tape : List SecAdvance.Row)
    (Q : Nat) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance) (advanceExperiment g a params Q)).run
        (packAdvance (initialBlind tape Q)) =
      advancePack <$> simulateQ (BlindCore.answer g) (blindExperiment a {params with history} tape Q) := by
  classical
  have zeroTape : eraseAdvance (initialBlind [] Q) = eraseAdvance (initialBlind tape Q) := by
    simp only [initialBlind, eraseAdvance]
  by_cases small : Q < 342783
  · simp only [advanceExperiment, blindExperiment, small, if_true, simulateQ_pure, StateT.run_pure,
      map_pure, advancePack, zeroTape]
  · simp only [advanceExperiment, blindExperiment, small, if_false, zeroTape, simulateQ_bind,
      StateT.run_bind, map_bind]
    rw [advance_disclose, bind_map_left]
    apply bind_congr
    rintro ⟨pk, st⟩
    dsimp only [advancePack]
    rw [advance_run_agrees g params history, bind_map_left]
    apply bind_congr
    rintro ⟨_ | (_ | f), st⟩
    · simp [advancePack]
    · simp [advancePack]
    · dsimp only [advancePack]
      rw [simulateQ_bind, StateT.run_bind]
      rw [advance_run_agrees g params history, bind_map_left]
      simp only [simulateQ_bind, map_bind]
      apply bind_congr
      rintro ⟨accepted, after⟩
      simp [advancePack, eraseAdvance]

private theorem tracked_online {α : Type} (p : AdvanceProgram α) (s : SecAdvance.State) (ghost : AdvanceGhost) :
    (simulateQ (SecAdvance.trackedHandler recordAdvance) p).run (s, ghost, []) =
      (fun z => (z.output, z.state, (ghost.1 + (z.calls.map advanceRate).sum, ghost.2 || z.hit), [])) <$>
        advanceObserved p s := by
  induction p using OracleComp.inductionOn generalizing s ghost with
  | pure x => simp [advanceObserved, construct_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, advanceObserved_query]
    simp only [SecAdvance.trackedHandler, StateT.run, recordAdvance, bind_map_left, map_bind,
      Functor.map_map, List.map_append, List.sum_append, ← add_assoc,
      ← Bool.or_assoc]
    cases q with
    | inl w =>
      simp only [SecAdvance.programmed, bind_map_left, AdvanceMark, decide_false, Bool.or_false]
      apply bind_congr
      intro x
      simpa only [recordAdvance, AdvanceMark, decide_false, Bool.or_false, StateT.run] using
        ih x.1 x.2 (recordAdvance (.inl w) x.1 s ghost)
    | inr m =>
      simp only [SecAdvance.programmed, bind_map_left, SecCoverage.probes, List.map_nil,
        List.sum_nil, add_zero]
      cases h : s.signed m with
      | some row =>
        simp only [SecAdvance.signFrom, h, pure_bind]
        simpa [recordAdvance, SecCoverage.probes, StateT.run] using
          ih row s (recordAdvance (.inr m) row s ghost)
      | none =>
        simp only [SecAdvance.signFrom, h, bind_map_left]
        apply bind_congr
        intro row
        simpa [recordAdvance, SecCoverage.probes, StateT.run] using
          ih row (SecAdvance.install s m row) (recordAdvance (.inr m) row s ghost)

private noncomputable def advanceFees (s : BlindState) : ENNReal :=
  (s.trace.map advanceRate).sum

private theorem advance_tape_bound (g : BlindCore.Table Address) (a : V1Adversary)
    (high : BlindCore.Table Address) (grinds : Address → BlindCore.GrindPrefix) (Q n : Nat) :
    let run := SecAdvance.sample n >>= fun t =>
      simulateQ (BlindCore.answer g) (blindExperiment a ⟨high, grinds, SecCoverage.history t⟩ t Q)
    Pr[fun z => z.2.advanced = true | run] ≤ expectedValue run (fun z => advanceFees z.2) := by
  let params : BlindParameters := ⟨high, grinds, []⟩
  let p := advanceExperiment g a params Q
  let run := SecAdvance.sample n >>= fun t =>
    simulateQ (BlindCore.answer g) (blindExperiment a ⟨high, grinds, SecCoverage.history t⟩ t Q)
  let view (z : Bool × BlindState) : AdvanceGhost := (advanceFees z.2, z.2.advanced)
  let summary (z : AdvanceObserved (Bool × BlindState)) : AdvanceGhost :=
    ((z.calls.map advanceRate).sum, z.hit)
  let tracked (t : List SecAdvance.Row) :=
    (simulateQ (SecAdvance.trackedHandler recordAdvance) p).run (SecAdvance.initial, (0, false), t)
  let project (z : (Bool × BlindState) × AdvanceState) : AdvanceGhost := z.2.2.1
  have projected : view <$> run = project <$> (SecAdvance.sample n >>= tracked) := by
    simp only [run, map_bind]
    apply bind_congr
    intro t
    have h := advance_experiment_agrees g a params (SecCoverage.history t) t Q
    have e : packAdvance (initialBlind t Q) = (SecAdvance.initial, (0, false), t) := by
      simp [initialBlind, packAdvance]
    rw [e] at h
    dsimp only [tracked, p]
    rw [h, Functor.map_map]
    rfl
  have e := SecAdvance.tracked_presample recordAdvance p SecAdvance.initial (0, false) n
  dsimp only at e
  have e' := congrArg (fun law => (fun z : (Bool × BlindState) × SecAdvance.State × AdvanceGhost => z.2.2) <$> law) e
  simp only [← evalSPMF_map, map_bind, Functor.map_map] at e'
  have law : 𝒮[view <$> run] = 𝒮[summary <$> advanceObserved p SecAdvance.initial] := by
    rw [projected]
    simp only [map_bind, tracked, project]
    rw [e', tracked_online, Functor.map_map]
    simp only [summary, zero_add, Bool.false_or]
  have ev : Pr[fun z => z.2.advanced = true | run] =
      Pr[fun z => z.hit = true | advanceObserved p SecAdvance.initial] := by
    change Pr[(fun z : AdvanceGhost => z.2 = true) ∘ view | run] =
      Pr[(fun z : AdvanceGhost => z.2 = true) ∘ summary | advanceObserved p SecAdvance.initial]
    rw [← probEvent_map, ← probEvent_map, ← probEvent_evalSPMF, law, probEvent_evalSPMF]
  have fee : expectedValue run (fun z => advanceFees z.2) =
      expectedValue (advanceObserved p SecAdvance.initial) (fun z => (z.calls.map advanceRate).sum) := by
    have eq : expectedValue (view <$> run) Prod.fst =
        expectedValue (summary <$> advanceObserved p SecAdvance.initial) Prod.fst := by
      simp only [expectedValue, evalSPMF_ext_iff.mp law]
    simpa only [map_eq_pure_bind, mean_bind, mean_pure, view, summary] using eq
  exact ev.le.trans ((advance_monitor_bound p).trans_eq fee.symm)

end BlindAdvance

end BlindExperiment

private theorem trace_risk_bound_with_reuse {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q)
    (key advance reuse binding : α → Prop) (receipt : Query → ENNReal)
    (cap : ∀ q, receipt q ≤ reuseCap q)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hr : Pr[reuse | p] ≤ expectedValue p (fun z => ((qs z).map receipt).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum)) :
    Pr[fun z => ((key z ∨ advance z) ∨ reuse z) ∨ binding z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ reuse z | p] + Pr[binding | p] :=
      probEvent_or_le _ _ _
    _ ≤ (Pr[fun z => key z ∨ advance z | p] + Pr[reuse | p]) + Pr[binding | p] :=
      add_le_add (probEvent_or_le _ _ _) le_rfl
    _ ≤ (Pr[key | p] + Pr[advance | p]) + Pr[reuse | p] + Pr[binding | p] :=
      add_le_add (add_le_add (probEvent_or_le _ _ _) le_rfl) le_rfl
    _ ≤ _ := by
      refine (add_le_add (add_le_add (add_le_add hk ha) hr) hb).trans ?_
      simp only [← expectedValue_add]
      refine (expectedValue_mono_of_support (fun z hz => trace_budget_with_reuse receipt cap (qs z) Q (bounded z hz))).trans_eq ?_
      have total : (∑' z : α, Pr[= z | p]) = 1 := by simp
      rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

/-- Sum the losses on the same bounded transcript used by all monitors. -/
theorem trace_risk_bound {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q)
    (key advance reuse binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hr : Pr[reuse | p] ≤ expectedValue p (fun z => ((qs z).map reuseRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum)) :
    Pr[fun z => ((key z ∨ advance z) ∨ reuse z) ∨ binding z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS :=
  trace_risk_bound_with_reuse p qs Q bounded key advance reuse binding reuseRate reuseRate_le_cap hk ha hr hb

noncomputable def withSigningTape {α : Type} (n : Nat) (run : List SecAdvance.Row → ProbComp α) :
    ProbComp (List SecAdvance.Row × α) :=
  SecAdvance.sample n >>= fun t => (fun z => (t, z)) <$> run t

private theorem bounded_tape_charge {α : Type} (n : Nat)
    (run : List SecAdvance.Row → ProbComp α) (qs : α → List Query) (reuse : α → Prop)
    (conditional : ∀ t, Pr[reuse | run t] ≤
      expectedValue (run t) (fun z => ((qs z).map (SecCoverage.rate (SecCoverage.history t))).sum)) :
    Pr[fun z => reuse z.2 ∧ SecReuseRisk.Regular (SecCoverage.history z.1) | withSigningTape n run] ≤
      expectedValue (withSigningTape n run) (fun z => ((qs z.2).map reuseCap).sum) := by
  classical
  rw [withSigningTape, probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
  apply expectedValue_mono
  intro t
  rw [probEvent_map]
  simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure, Function.comp_def]
  by_cases good : SecReuseRisk.Regular (SecCoverage.history t)
  · simp only [good, and_true]
    refine (conditional t).trans (expectedValue_mono _ fun z => ?_)
    have rate (q : Query) : SecCoverage.rate (SecCoverage.history t) q ≤ reuseCap q := by
      by_cases ht : tagOf q = 3
      · simpa only [SecCoverage.rate, reuseCap, ht, if_true, BlindCore.risk] using
          SecReuseRisk.regular_density (SecCoverage.history t) good
      · simp [SecCoverage.rate, reuseCap, ht]
    induction qs z with
    | nil => simp
    | cons q qs ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (rate q) ih
  · simp [good]

/-- Sum the four charges on a single adaptive trace. The work already paid
    for key generation covers the probability of irregular signing tapes. -/
theorem adaptive_tape_risk {α : Type} (n Q : Nat) (hn : n ≤ LIFETIME) (start : 342783 ≤ Q)
    (run : List SecAdvance.Row → ProbComp α) (qs : α → List Query)
    (key advance binding : List SecAdvance.Row × α → Prop) (reuse : α → Prop)
    (bounded : ∀ z ∈ support (withSigningTape n run), (qs z.2).length ≤ Q - 342783)
    (hk : Pr[key | withSigningTape n run] ≤
      expectedValue (withSigningTape n run) (fun z => ((qs z.2).map keyRate).sum))
    (ha : Pr[advance | withSigningTape n run] ≤
      expectedValue (withSigningTape n run) (fun z => ((qs z.2).map advanceRate).sum))
    (hr : ∀ t, Pr[reuse | run t] ≤
      expectedValue (run t) (fun z => ((qs z).map (SecCoverage.rate (SecCoverage.history t))).sum))
    (hb : Pr[binding | withSigningTape n run] ≤
      expectedValue (withSigningTape n run) (fun z => ((qs z.2).map bindingRate).sum)) :
    Pr[fun z => ((key z ∨ advance z) ∨ reuse z.2) ∨ binding z | withSigningTape n run] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  classical
  let law := withSigningTape n run
  let regularReuse (z : List SecAdvance.Row × α) := reuse z.2 ∧ SecReuseRisk.Regular (SecCoverage.history z.1)
  let regularBad (z : List SecAdvance.Row × α) := ((key z ∨ advance z) ∨ regularReuse z) ∨ binding z
  let irregular (z : List SecAdvance.Row × α) := ¬ SecReuseRisk.Regular (SecCoverage.history z.1)
  have regs : Pr[regularBad | law] ≤ ((Q - 342783 : Nat) : ENNReal) / 2 ^ SECURITY_BITS :=
    trace_risk_bound_with_reuse law (fun z => qs z.2) (Q - 342783) bounded
      key advance regularReuse binding reuseCap (fun _ => le_rfl) hk ha
      (bounded_tape_charge n run qs reuse hr) hb
  have badTape :
      Pr[irregular | law] = Pr[fun t => ¬ SecReuseRisk.Regular (SecCoverage.history t) | SecAdvance.sample n] := by
    change Pr[irregular | withSigningTape n run] = _
    rw [withSigningTape, probEvent_bind_eq_expectedValue,
      ← SecCoverage.mean_indicator (SecAdvance.sample n)
        (fun t => ¬ SecReuseRisk.Regular (SecCoverage.history t))]
    apply congrArg (expectedValue (SecAdvance.sample n))
    funext t
    rw [probEvent_map]
    by_cases h : SecReuseRisk.Regular (SecCoverage.history t) <;> simp [Function.comp_def, irregular, h]
  have cost : ((2 : ENNReal) ^ (118 : Nat))⁻¹ ≤ (342783 : ENNReal) / 2 ^ SECURITY_BITS := by
    have h : (2 : ENNReal) ^ SECURITY_BITS = 2 ^ 9 * 2 ^ 118 := by rw [← pow_add]; rfl
    rw [h, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity)), ← mul_assoc]
    suffices coef : (1 : ENNReal) ≤ 342783 * ((2 : ENNReal) ^ (9 : Nat))⁻¹ by
      simpa only [one_mul] using mul_le_mul' coef (le_rfl : ((2 : ENNReal) ^ (118 : Nat))⁻¹ ≤ _)
    calc
      (1 : ENNReal) = ((2 : ENNReal) ^ (9 : Nat)) * ((2 : ENNReal) ^ (9 : Nat))⁻¹ :=
        (ENNReal.mul_inv_cancel (by positivity) (by simp)).symm
      _ ≤ _ := mul_le_mul' (by norm_num) le_rfl
  have mono : ∀ z, ((key z ∨ advance z) ∨ reuse z.2) ∨ binding z → regularBad z ∨ irregular z := by
    intro z hz
    by_cases ht : SecReuseRisk.Regular (SecCoverage.history z.1)
    · exact Or.inl (by simpa only [regularBad, regularReuse, ht, and_true] using hz)
    · exact Or.inr ht
  calc
    _ ≤ Pr[fun z => regularBad z ∨ irregular z | law] := probEvent_mono (fun z _ => mono z)
    _ ≤ Pr[regularBad | law] + Pr[irregular | law] := probEvent_or_le _ _ _
    _ ≤ ((Q - 342783 : Nat) : ENNReal) / 2 ^ SECURITY_BITS +
        (342783 : ENNReal) / 2 ^ SECURITY_BITS := by
      rw [badTape]
      exact add_le_add regs ((SecReuseRisk.irregular_tape n hn).trans cost)
    _ = _ := by
      simp only [div_eq_mul_inv, ← add_mul]
      have h : ((Q - 342783 : Nat) : ENNReal) + 342783 = (Q : ENNReal) := by
        exact_mod_cast Nat.sub_add_cancel start
      rw [h]

attribute [local irreducible] SecAdvance.sample withSigningTape blindLaw

section AdvanceLaw

open OracleSpec
open SecBlindGame (Address)
open SecCoverage (mean_bind mean_pure)

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem expectedValue_law {α : Type} {p q : ProbComp α}
    (law : 𝒮[p] = 𝒮[q]) (fee : α → ENNReal) :
    expectedValue p fee = expectedValue q fee := by
  simp only [expectedValue, evalSPMF_ext_iff.mp law]

private theorem mean_swap_bound {α β γ : Type} (p : ProbComp α) (q : ProbComp β)
    (k : α → β → ProbComp γ) (event : γ → Prop) (fee : γ → ENNReal)
    (bound : ∀ b, Pr[event | p >>= fun a => k a b] ≤
      expectedValue (p >>= fun a => k a b) fee) :
    Pr[event | p >>= fun a => q >>= fun b => k a b] ≤
      expectedValue (p >>= fun a => q >>= fun b => k a b) fee := by
  rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
    expectedValue_law (evalSPMF_bind_bind_swap p q k) fee, mean_bind]
  exact expectedValue_mono _ bound

private noncomputable def answeredBlind (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    ProbComp (Bool × BlindState) := do
  let high ← $ᵗ BlindCore.Table Address
  let grind ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let g ← $ᵗ BlindCore.Table Address
  let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grind pos),
    SecCoverage.history tape⟩
  simulateQ (BlindCore.answer g) (blindExperiment a params tape Q)

private theorem answeredBlind_law (a : V1Adversary) (Q : Nat) (tape : List SecAdvance.Row) :
    𝒮[(fun z : MonitoredOutput => z.1.1) <$> blindLaw a Q tape] = 𝒮[answeredBlind a Q tape] := by
  simp only [blindLaw, map_bind, Functor.map_map]
  have drop (out : (Bool × BlindState) × (BlindCore.Record Address × Bool)) :
      𝒮[(fun _ : SecretKey => out.1) <$> ($ᵗ SecretKey)] = 𝒮[(pure out.1 : ProbComp _)] := by
    apply evalSPMF_ext
    intro x
    rw [map_eq_pure_bind, probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  have erase := evalSPMF_bind_congr' (monitored a Q tape) drop
  rw [erase, ← map_eq_pure_bind]
  simp only [monitored, answeredBlind, map_bind]
  refine evalSPMF_bind_congr' _ fun high => evalSPMF_bind_congr' _ fun grind =>
    evalSPMF_bind_congr' _ fun g => ?_
  rw [BlindCore.monitor_projection]

/-- The advance flag costs at most the accumulated allowance of digest
    queries in the same execution, averaged over the full signing tape. -/
theorem blindLaw_advance (a : V1Adversary) (Q n : Nat) :
    Pr[fun z => z.2.1.1.2.advanced = true | withSigningTape n (blindLaw a Q)] ≤
      expectedValue (withSigningTape n (blindLaw a Q)) (fun z => ((monitoredTrace z.2).map advanceRate).sum) := by
  let p := withSigningTape n (blindLaw a Q)
  let visible := SecAdvance.sample n >>= answeredBlind a Q
  let getOutput : List SecAdvance.Row × MonitoredOutput → Bool × BlindState := fun z => z.2.1.1
  have law : 𝒮[getOutput <$> p] = 𝒮[visible] := by
    simp only [p, withSigningTape, visible, map_bind, Functor.map_map, getOutput]
    exact evalSPMF_bind_congr' _ fun t => answeredBlind_law a Q t
  have event :
      Pr[fun z => z.2.1.1.2.advanced = true | p] = Pr[fun z => z.2.advanced = true | visible] := by
    change Pr[(fun z : Bool × BlindState => z.2.advanced = true) ∘ getOutput | p] = _
    rw [← probEvent_map, ← probEvent_evalSPMF, law, probEvent_evalSPMF]
  have fee : expectedValue p (fun z => ((monitoredTrace z.2).map advanceRate).sum) =
      expectedValue visible (fun z => advanceFees z.2) := by
    rw [← expectedValue_law law (fun z => advanceFees z.2)]
    simp only [map_eq_pure_bind, mean_bind, mean_pure, advanceFees, getOutput, monitoredTrace]
  change Pr[fun z => z.2.1.1.2.advanced = true | p] ≤
    expectedValue p (fun z => ((monitoredTrace z.2).map advanceRate).sum)
  rw [event, fee]
  change Pr[fun z => z.2.advanced = true | SecAdvance.sample n >>= answeredBlind a Q] ≤
    expectedValue (SecAdvance.sample n >>= answeredBlind a Q) (fun z => advanceFees z.2)
  unfold answeredBlind
  apply mean_swap_bound
  intro high
  apply mean_swap_bound
  intro grind
  apply mean_swap_bound
  intro g
  exact advance_tape_bound g a high (fun pos => SecFinalTransfer.selectPrefix (grind pos)) Q n

end AdvanceLaw

theorem blindLaw_binding (a : V1Adversary) (Q : Nat) :
    Pr[fun z => z.2.1.2.2 = true | withSigningTape LIFETIME (blindLaw a Q)] ≤
      expectedValue (withSigningTape LIFETIME (blindLaw a Q))
        (fun z => ((monitoredTrace z.2).map bindingRate).sum) := by
  rw [withSigningTape, probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
  apply expectedValue_mono
  intro t
  rw [probEvent_map]
  simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure]
  exact blindLaw_binding_fixed a Q t

def blindBad (z : List SecAdvance.Row × MonitoredOutput) : Prop :=
  (((∃ q ∈ monitoredTrace z.2, SecretRequest z.2.2 q) ∨ z.2.1.1.2.advanced = true) ∨
    z.2.1.1.2.covered = true) ∨ z.2.1.2.2 = true

set_option maxRecDepth 8192 in
/-- All four risk allowances use the trace of the same adaptive blind execution. -/
theorem blindLaw_risk (a : V1Adversary) (Q : Nat) (start : 342783 ≤ Q) :
    Pr[blindBad | withSigningTape LIFETIME (blindLaw a Q)] ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have traces (z) (hz : z ∈ support (withSigningTape LIFETIME (blindLaw a Q))) :
      (monitoredTrace z.2).length ≤ Q - 342783 := by
    rw [withSigningTape, mem_support_bind_iff] at hz
    obtain ⟨tape, _, ht⟩ := hz
    rw [support_map] at ht
    obtain ⟨out, hout, rfl⟩ := ht
    exact blindLaw_trace a Q tape out hout
  have key :
      Pr[fun z => ∃ q ∈ monitoredTrace z.2, SecretRequest z.2.2 q |
        withSigningTape LIFETIME (blindLaw a Q)] ≤
        expectedValue (withSigningTape LIFETIME (blindLaw a Q))
          (fun z => ((monitoredTrace z.2).map keyRate).sum) := by
    rw [withSigningTape, probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
    apply expectedValue_mono
    intro t
    rw [probEvent_map]
    simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure]
    exact blindLaw_key a Q t
  exact adaptive_tape_risk LIFETIME Q le_rfl start (blindLaw a Q) monitoredTrace
    (fun z => ∃ q ∈ monitoredTrace z.2, SecretRequest z.2.2 q) (fun z => z.2.1.1.2.advanced = true)
    (fun z => z.2.1.2.2 = true) (fun z => z.1.1.2.covered = true) traces
    key (blindLaw_advance a Q LIFETIME) (blindLaw_coverage a Q) (blindLaw_binding a Q)

section TerminalTransfer

open Spec Extraction Digits SecPlantedTransfer
open SecBlindGame (Address)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- A clear verifier trace exposes the precise FORS and WOTS inputs required
    by extraction. A covered digest already installed by signing can only
    reproduce the logged signature. -/
theorem terminal_clear_of_reads (h : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes 4602)
    (log : SigningLog Images.submission.sizes) (digests : SecAdvance.State) (history : List (BitVec 256))
    (low high : BlindCore.Table Address) (grindTable : Address → BlindCore.GrindPrefix)
    (seen : BlindCore.Record Address) (trace : List Query)
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (sound : SecBlindGame.Sound low seen)
    (target : ∀ a, (grindTable a).target = ((grindTable a).answer (grindTable a).last).extractLsb' 0 128)
    (honest : ∀ (tree : BitVec 64) (l : Fin 5),
      SecFinalTransfer.InstalledPrefix h l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
        (childAt h sk tree l.val) (grindTable (SecBlindGame.grindPosition l.val (leafAt tree l.val) (treeAt tree (l.val + 1)))))
    (reads : FrameReads h low trace seen) (grinds : GrindReads h low grindTable trace)
    (verified : v1VerifyStructF h msg (v1KeygenF h sk) (decodeSig wire) = true)
    (fresh : ¬ log.Contains msg wire)
    (queried : ∀ q ∈ SecBlindGame.queryTrace h
      (SecBlindGame.verifyOracle msg (v1KeygenF h sk) (decodeSig wire)), q ∈ trace)
    (cached : let q := reqHMsg (decodeSig wire).rand msg; digests.cache q = some (h q))
    (clear : SecCoverage.GoodCache (history.map SecCoverage.fields) digests)
    (logged : ∀ m r, digests.signed m = some r →
      loNode r.1 = loNode (h (reqPrfMsg (skPrf sk) m)) ∧
        ∃ e ∈ log, e.1 = m ∧ e.2 = (v1SignStructF h sk m).map encodeSig)
    (forsExposed : ∀ tree (k : Fin 8) i, i < 65536 →
      seen (SecBlindGame.forsSecretAt k.val i tree) ≠ none →
      ∃ d ∈ history, (parseDigest d).1 = tree ∧ (parseDigest d).2 k = i)
    (wotsExposed : ∀ (tree : BitVec 64) (l : Fin 5) (c : Fin 22) i, i < digitMax c →
      seen (SecBlindGame.chainAt l.val (leafAt tree l.val) c.val i (treeAt tree (l.val + 1))) ≠ none →
      ∃ g, grindCtrF h l.val (leafAt tree l.val) (treeAt tree (l.val + 1)) (childAt h sk tree l.val) = some g ∧
        extractDigit g.2.1 g.2.2 c ≤ i) : False := by
  let sig := decodeSig wire
  let digest := h (reqHMsg sig.rand msg)
  let d := parseDigest digest
  have within (k : Fin 8) : d.2 k < 65536 := SecFinalTransfer.forsIndex_lt digest k
  have allQueries (roots : Nat → Node)
      (start : roots 0 = loNode (h (reqForsCompress d.1 (forsRoots h d.1 d.2 sig))))
      (path : VerifyPath h sig d.1 roots) :
      ∀ q ∈ SecBlindGame.verificationQueries h sk msg sig roots, q ∈ trace := by
    intro q hq
    apply queried q
    rwa [SecBlindGame.queryTrace_verifyOracle h sk msg _ sig roots
      (SecBlindGame.accepted_powField h msg (v1KeygenF h sk) sig verified) start path]
  obtain ⟨roots, start, _, path⟩ := SecBlindGame.accepted_path h msg (v1KeygenF h sk) sig verified
  have forsQueries (pair) (mem : pair ∈ SecBlindGame.forsPairs h sk sig d.1 d.2) : pair.1 ∈ trace :=
    allQueries roots start path _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨pair, mem, rfl⟩)))
  have checks : VerificationChecks h sk msg sig := by
    refine ⟨fors_checks installed reads sound sig d.1 d.2 within forsQueries, ?_⟩
    dsimp only
    intro rs first steps l
    let leaf := leafAt d.1 l.val
    let addr := treeAt d.1 (l.val + 1)
    let q := reqWotsGrind l.val leaf (sig.layers l).ctr.toNat addr (rs l.val)
    have layerQueries (r) (mem : r ∈ q :: (SecBlindGame.layerPairs h sk (sig.layers l)
        l addr leaf (rs l.val)).map Prod.fst) : r ∈ trace :=
      allQueries rs first steps r (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, mem⟩)))
    exact layer_checks installed reads sound (sig.layers l) l addr leaf (SecFinalTransfer.leafAt_lt d.1 l.val)
      (rs l.val) (childAt h sk d.1 l.val)
      (fun p hp => layerQueries p.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      (wotsExposed d.1 l) (grind_no_collision installed grindTable d.1 l (sig.layers l).ctr
        (rs l.val) trace grinds (layerQueries q List.mem_cons_self) target (honest d.1 l))
  apply terminal_clear h sk msg wire log digests history verified fresh checks cached clear logged
  dsimp only
  intro k same
  let actual := reqForsLeaf k.val (d.2 k) d.1 (sig.fors k).skLeaf
  let canonical := reqForsLeaf k.val (d.2 k) d.1 (forsSecretF h sk d.1 k (d.2 k))
  have read : actual ∈ trace := forsQueries (actual, canonical)
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩))
  have canonicalRead : canonical ∈ trace := by
    change (sig.fors k).skLeaf = forsSecretF h sk d.1 k (d.2 k) at same
    unfold actual at read
    rwa [same] at read
  have seenSecret := fors_secret_seen installed reads d.1 k (d.2 k) (within k) canonicalRead
  exact forsExposed d.1 k (d.2 k) (within k) (by rw [seenSecret]; exact Option.some_ne_none _)

end TerminalTransfer

set_option maxRecDepth 8192 in
/-- The measured security bound follows from a transfer of the planted
    experiment's wins to the monitored events. -/
theorem security_of_planted_transfer (href : V1OutputRefines) (hcalls : V1CallsLowerBound)
    (transfer : ∀ (a : V1Adversary) (Q : Nat), 342783 ≤ Q →
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | plantedExperiment a] ≤
        Pr[blindBad | withSigningTape LIFETIME (blindLaw a Q)]) :
    Images.submission.Security := by
  intro a Q _
  change Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] ≤ _
  by_cases enough : 342783 ≤ Q
  · exact (planted_experiment_dom href hcalls a Q).trans
      ((transfer a Q enough).trans (blindLaw_risk a Q enough))
  · rw [security_below_keygen href hcalls a Q (Nat.lt_of_not_ge enough)]
    exact zero_le

end ShrincsGolfCandidate.V1.Security
