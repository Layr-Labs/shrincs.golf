import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.SecTransfer
import ShrincsGolfCandidate.V3.SecAdvance
import ShrincsGolfCandidate.V3.SecCoverage

namespace ShrincsGolfCandidate.V3.Security

open ShrincsGolf OracleComp OracleComp.EvalDist Requests SecCodec SecAdvance SecCoverage
open scoped ENNReal

set_option linter.constructorNameAsVariable false

def V3OutputRefines : Prop :=
  (∀ h sk, (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output = (Spec.v3SignStructF h sk msg).map Spec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
    if Spec.v3VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none)

def V3CallsLowerBound : Prop :=
  (∀ h sk, Spec.KEYGEN_CALLS ≤ Spec.hashCalls h (Images.submission.run .keygen sk)) ∧
  (∀ h sk msg, Spec.signCallsF h sk msg ≤ Spec.hashCalls h (Images.submission.run .sign (sk, msg))) ∧
  (∀ h msg pk sig, Spec.verifyCallsF h msg (Spec.decodeSig sig) ≤ Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)))

/-- The fixed-oracle V3 functions, with the costs used by the reduction. -/
def entries (h : Hash) : SecTransfer.Entries Images.submission.sizes
  | .keygen, sk => (some (Spec.v3KeygenF h sk), Spec.KEYGEN_CALLS)
  | .sign, (sk, msg) => ((Spec.v3SignStructF h sk msg).map Spec.encodeSig,
      Spec.signCallsF h sk msg)
  | .verify, (msg, pk, sig) =>
    (if Spec.v3VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none,
      Spec.verifyCallsF h msg (Spec.decodeSig sig))

attribute [local irreducible] Submission.run Spec.v3KeygenF Spec.v3SignStructF
  Spec.v3VerifyStructF Spec.signCallsF Spec.verifyCallsF Spec.encodeSig

private theorem calls_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    SecTransfer.calls h p = Spec.hashCalls h p := rfl

private theorem refines_entries (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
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
theorem experiment_dom (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
    (a : Adversary Images.submission.sizes) (extra : Finset Query) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
        SecTransfer.idealExperiment Images.submission entries a extra] :=
  SecTransfer.idealExperiment_dom Images.submission entries (refines_entries href hcalls) a extra Q

/-- A call budget below the key-generation charge leaves no winning runs. -/
theorem security_below_keygen (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
    (a : Adversary Images.submission.sizes) (Q : Nat) (small : Q < Spec.KEYGEN_CALLS) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] = 0 := by
  apply le_antisymm _ zero_le
  refine (experiment_dom href hcalls a ∅ Q).trans ?_
  rw [SecTransfer.idealExperiment, probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun g => le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq
    (by simp [expectedValue])
  intro r hr hrWin
  exact (not_le_of_gt small) ((SecTransfer.specGame_keygen_cost _ _ a Spec.KEYGEN_CALLS (fun _ => le_rfl) r hr).trans hrWin.2)

private theorem pack_hiNode (x : BitVec 256) : Spec.packNode16 (Spec.skPrfOf x) = x.extractLsb' 128 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Spec.packNode16, Spec.skPrfOf, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi]
  split <;> rename_i hh
  · simp [hh]
  · have hb : i - 64 < 64 := by omega
    have he : 192 + (i - 64) = 128 + i := by omega
    simp [hb, he]

private theorem uniform_hiNode (target : Node) :
    Pr[fun x : BitVec 256 => Spec.skPrfOf x = target | ($ᵗ BitVec 256)] = BlindCore.risk := by
  have he (x : BitVec 256) :
      Spec.skPrfOf x = target ↔ x.extractLsb' 128 128 = Spec.packNode16 target := by
    rw [← pack_hiNode]
    exact ⟨congrArg _, fun h => by
      simpa only [Spec.unpackNode16_packNode16] using congrArg Spec.unpackNode16 h⟩
  simp only [he]
  exact BlindCore.uniform_high_answer _

def SeedRequest (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 1 ∧ queryNode q 2 = Spec.skSeedOf sk

def SecretRequest (sk : SecretKey) (q : Query) : Prop :=
  SeedRequest sk q ∨ ∃ m, reqPrfMsg (Spec.skPrfOf sk) m = q

noncomputable def keyRate (q : Query) : ENNReal :=
  if tagOf q = 1 ∨ tagOf q = 2 then BlindCore.risk else 0

noncomputable def bindingRate (q : Query) : ENNReal :=
  if tagOf q = 0 then BlindCore.risk + BlindCore.unitRisk else 0

private theorem seed_request_tag {sk : SecretKey} {q : Query}
    (h : SeedRequest sk q) : tagOf q = 1 := by
  exact h.1

private theorem seed_request_input {sk : SecretKey} {q : Query}
    (h : SeedRequest sk q) : queryNode q 2 = loNode sk := by
  exact h.2

theorem key_guess (q : Query) :
    Pr[fun sk : SecretKey => SecretRequest sk q | ($ᵗ SecretKey)] ≤ keyRate q := by
  by_cases h1 : tagOf q = 1
  · rw [keyRate, if_pos (Or.inl h1)]
    refine (probEvent_mono ?_).trans (uniform_loNode (queryNode q 2)).le
    intro sk _ hs
    rcases hs with hs | ⟨m, rfl⟩
    · exact (seed_request_input hs).symm
    · rw [tagOf_reqPrfMsg] at h1
      cases h1
  · by_cases h2 : tagOf q = 2
    · rw [keyRate, if_pos (Or.inr h2)]
      refine (probEvent_mono ?_).trans (uniform_hiNode (queryNode q 2)).le
      intro sk _ hs
      rcases hs with hs | ⟨m, rfl⟩
      · exact (h1 (seed_request_tag hs)).elim
      · symm
        exact queryNode_qBlock1_2 _ _ _
          (m.extractLsb' 0 64, m.extractLsb' 64 64)
          (m.extractLsb' 128 64, m.extractLsb' 192 64)
    · have h (sk : SecretKey) : ¬ SecretRequest sk q := by
        rintro (hs | ⟨m, rfl⟩)
        · exact h1 (seed_request_tag hs)
        · exact h2 (tagOf_reqPrfMsg _ _)
      simp [keyRate, h1, h2, h]

theorem one_call_rates (q : Query) :
    keyRate q + advanceRate q + coverageRate q + bindingRate q ≤ 2 * BlindCore.risk := by
  by_cases h0 : tagOf q = 0
  · have hu : BlindCore.unitRisk ≤ BlindCore.risk := by
      rw [← BlindCore.risk_mul_risk]
      exact mul_le_of_le_one_right zero_le (by norm_num [BlindCore.risk])
    simpa [keyRate, advanceRate, coverageRate, bindingRate, h0, two_mul] using
      (add_le_add (le_refl BlindCore.risk) hu)
  · by_cases h1 : tagOf q = 1
    · simp [keyRate, advanceRate, coverageRate, bindingRate, h1, two_mul]
    · by_cases h2 : tagOf q = 2
      · simp [keyRate, advanceRate, coverageRate, bindingRate, h2, two_mul]
      · by_cases h3 : tagOf q = 3 <;>
          simp [keyRate, advanceRate, coverageRate, bindingRate, h0, h1, h2, h3, two_mul]

theorem one_call_precise_rates (q : Query) :
    keyRate q + advanceRate q + bindingRate q ≤ BlindCore.risk + BlindCore.unitRisk := by
  by_cases h0 : tagOf q = 0
  · simp [keyRate, advanceRate, bindingRate, h0]
  · by_cases h1 : tagOf q = 1
    · simp [keyRate, advanceRate, bindingRate, h1]
    · by_cases h2 : tagOf q = 2
      · simp [keyRate, advanceRate, bindingRate, h2]
      · by_cases h3 : tagOf q = 3 <;>
          simp [keyRate, advanceRate, bindingRate, h0, h1, h2, h3]

theorem precise_trace_rates (qs : List Query) :
    (qs.map keyRate).sum + (qs.map advanceRate).sum + (qs.map bindingRate).sum ≤
      (qs.length : ENNReal) * (BlindCore.risk + BlindCore.unitRisk) := by
  simp only [← List.sum_map_add]
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm ((qs.length : ENNReal) * (BlindCore.risk + BlindCore.unitRisk))]
    exact add_le_add (one_call_precise_rates q) ih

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

private theorem twice_risk : 2 * BlindCore.risk = ((2 : ENNReal) ^ (127 : Nat))⁻¹ := by
  have hn : (2 : ENNReal) ≠ 0 := by norm_num
  have ht : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hp : (2 : ENNReal) ^ (127 : Nat) ≠ 0 := pow_ne_zero _ hn
  change (2 : ENNReal) * ((2 : ENNReal) ^ (127 + 1 : Nat))⁻¹ = _
  rw [pow_succ, ENNReal.mul_inv (Or.inl hp) (Or.inr hn)]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hn ht, mul_one]

/-- In the nontrivial budget range, the key-generation charge absorbs the
    pair-test term in the uniform per-query bound. -/
theorem precise_budget (Q : Nat) (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127) :
    ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (BlindCore.risk + BlindCore.unitRisk) ≤
      (Q : ENNReal) * BlindCore.risk := by
  have hn : (2 : ENNReal) ^ (128 : Nat) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : (2 : ENNReal) ^ (128 : Nat) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have scale : (2 : ENNReal) ^ (128 : Nat) * BlindCore.unitRisk = BlindCore.risk := by
    rw [← BlindCore.risk_mul_risk, ← mul_assoc, ENNReal.mul_inv_cancel hn ht, one_mul]
  have steps : ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) ≤ (2 : ENNReal) ^ (128 : Nat) := by
    have h : Q - Spec.KEYGEN_CALLS ≤ 2 ^ 128 :=
      (Nat.sub_le _ _).trans (small.le.trans (Nat.pow_le_pow_right (by decide) (by decide)))
    exact_mod_cast h
  have charged : (1 : ENNReal) ≤ (Spec.KEYGEN_CALLS : ENNReal) := by norm_num [Spec.KEYGEN_CALLS]
  have allowance : ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.unitRisk ≤
      (Spec.KEYGEN_CALLS : ENNReal) * BlindCore.risk :=
    ((mul_le_mul' steps le_rfl).trans_eq scale).trans
      (by simpa only [one_mul] using mul_le_mul' charged (le_refl BlindCore.risk))
  rw [mul_add]
  calc
    _ ≤ ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.risk +
        (Spec.KEYGEN_CALLS : ENNReal) * BlindCore.risk := add_le_add le_rfl allowance
    _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

theorem combine_precise_budget (Q : Nat) (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    {keyAdvanceBinding coverage : ENNReal}
    (first : keyAdvanceBinding ≤ ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) *
      (BlindCore.risk + BlindCore.unitRisk))
    (second : coverage ≤ (Q : ENNReal) * BlindCore.risk) :
    keyAdvanceBinding + coverage ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  calc
    _ ≤ (Q : ENNReal) * BlindCore.risk + (Q : ENNReal) * BlindCore.risk :=
      add_le_add (first.trans (precise_budget Q enough small)) second
    _ = _ := by
      rw [← mul_add, ← two_mul, twice_risk, div_eq_mul_inv, SECURITY_BITS]

/-- Sum the deterministic rates on the bounded adaptive trace and use
    the separate mean coverage bound for the signing tape. -/
theorem trace_risk_bound_precise {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - Spec.KEYGEN_CALLS)
    (key advance coverage binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * BlindCore.risk) :
    Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have charged : Pr[key | p] + Pr[advance | p] + Pr[binding | p] ≤
      ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (BlindCore.risk + BlindCore.unitRisk) := by
    refine (add_le_add (add_le_add hk ha) hb).trans ?_
    simp only [← expectedValue_add]
    refine (expectedValue_mono_of_support (fun z hz => (precise_trace_rates (qs z)).trans ?_)).trans_eq
      (SecCoverage.mean_const p _)
    exact mul_le_mul' (by exact_mod_cast bounded z hz) le_rfl
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ binding z | p] + Pr[coverage | p] :=
      probEvent_or_le _ _ _
    _ ≤ Pr[key | p] + Pr[advance | p] + Pr[binding | p] + Pr[coverage | p] :=
      add_le_add ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)) le_rfl
    _ ≤ _ := combine_precise_budget Q enough small charged hc

theorem combine_precise_budget_slack (Q slack : Nat) (hslack : 2 * slack + 1 ≤ Spec.KEYGEN_CALLS)
    (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q + slack < 2 ^ 128)
    {keyAdvanceBinding coverage : ENNReal}
    (first : keyAdvanceBinding ≤ ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) *
      (BlindCore.risk + BlindCore.unitRisk))
    (second : coverage ≤ ((Q + slack : Nat) : ENNReal) * BlindCore.risk) :
    keyAdvanceBinding + coverage ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have hn : (2 : ENNReal) ^ (128 : Nat) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : (2 : ENNReal) ^ (128 : Nat) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have scale : (2 : ENNReal) ^ (128 : Nat) * BlindCore.unitRisk = BlindCore.risk := by
    rw [← BlindCore.risk_mul_risk, ← mul_assoc, ENNReal.mul_inv_cancel hn ht, one_mul]
  have steps : ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) ≤ (2 : ENNReal) ^ (128 : Nat) := by
    have h : Q + slack - Spec.KEYGEN_CALLS ≤ 2 ^ 128 := (Nat.sub_le _ _).trans small.le
    exact_mod_cast h
  have unitBound : ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.unitRisk ≤
      (1 : ENNReal) * BlindCore.risk := by
    simpa only [one_mul] using (mul_le_mul' steps le_rfl).trans_eq scale
  have natSum : (Q + slack - Spec.KEYGEN_CALLS) + 1 + (Q + slack) ≤ 2 * Q := by omega
  have realSum : ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) + 1 + ((Q + slack : Nat) : ENNReal) ≤
      ((2 * Q : Nat) : ENNReal) := by exact_mod_cast natSum
  calc
    keyAdvanceBinding + coverage
      ≤ ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (BlindCore.risk + BlindCore.unitRisk) +
          ((Q + slack : Nat) : ENNReal) * BlindCore.risk := add_le_add first second
    _ = ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.risk +
        ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.unitRisk +
        ((Q + slack : Nat) : ENNReal) * BlindCore.risk := by rw [mul_add]
    _ ≤ ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * BlindCore.risk +
        (1 : ENNReal) * BlindCore.risk + ((Q + slack : Nat) : ENNReal) * BlindCore.risk :=
      add_le_add (add_le_add le_rfl unitBound) le_rfl
    _ = (((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) + 1 + ((Q + slack : Nat) : ENNReal)) *
        BlindCore.risk := by rw [← add_mul, ← add_mul]
    _ ≤ ((2 * Q : Nat) : ENNReal) * BlindCore.risk := mul_le_mul' realSum le_rfl
    _ = (Q : ENNReal) * (2 * BlindCore.risk) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ENNReal), mul_assoc]
    _ = (Q : ENNReal) / 2 ^ SECURITY_BITS := by rw [twice_risk, div_eq_mul_inv, SECURITY_BITS]

theorem trace_risk_bound_precise_slack {α : Type} (p : ProbComp α) (qs : α → List Query)
    (Q slack : Nat) (hslack : 2 * slack + 1 ≤ Spec.KEYGEN_CALLS)
    (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q + slack < 2 ^ 128)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q + slack - Spec.KEYGEN_CALLS)
    (key advance coverage binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum))
    (hc : Pr[coverage | p] ≤ ((Q + slack : Nat) : ENNReal) * BlindCore.risk) :
    Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have charged : Pr[key | p] + Pr[advance | p] + Pr[binding | p] ≤
      ((Q + slack - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (BlindCore.risk + BlindCore.unitRisk) := by
    refine (add_le_add (add_le_add hk ha) hb).trans ?_
    simp only [← expectedValue_add]
    refine (expectedValue_mono_of_support (fun z hz => (precise_trace_rates (qs z)).trans ?_)).trans_eq
      (SecCoverage.mean_const p _)
    exact mul_le_mul' (by exact_mod_cast bounded z hz) le_rfl
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ binding z | p] + Pr[coverage | p] :=
      probEvent_or_le _ _ _
    _ ≤ Pr[key | p] + Pr[advance | p] + Pr[binding | p] + Pr[coverage | p] :=
      add_le_add ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)) le_rfl
    _ ≤ _ := combine_precise_budget_slack Q slack hslack enough small charged hc

/-- Average the conditional coverage loss over an independent signing history. -/
theorem coverage_tape_bound {α : Type} (n Q : Nat) (lifetime : n ≤ LIFETIME)
    (run : List BgsCode.HMsgDecoded → ProbComp α) (covered : α → Prop)
    (charge : ∀ history, Pr[covered | run history] ≤ (Q : ENNReal) * density history) :
    Pr[covered | (List.ofFn <$> ($ᵗ (Fin n → BgsCode.HMsgDecoded))) >>= run] ≤
      (Q : ENNReal) * BlindCore.risk := by
  let histories := List.ofFn <$> ($ᵗ (Fin n → BgsCode.HMsgDecoded))
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ charge).trans ?_
  have factor : expectedValue histories (fun history => (Q : ENNReal) * density history) =
      (Q : ENNReal) * expectedValue histories density := by
    rw [expectedValue, expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun history => mul_left_comm _ _ _
  change expectedValue histories (fun history => (Q : ENNReal) * density history) ≤ _
  rw [factor]
  exact mul_le_mul' le_rfl (mean_density n lifetime)

theorem trace_budget (qs : List Query) (Q : Nat) (budget : qs.length ≤ Q) :
    (qs.map keyRate).sum + (qs.map advanceRate).sum + (qs.map coverageRate).sum +
      (qs.map bindingRate).sum ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  simp only [← List.sum_map_add, SECURITY_BITS, div_eq_mul_inv, ← twice_risk]
  have sum_le (xs : List Query) :
      (xs.map (fun q => keyRate q + advanceRate q + coverageRate q + bindingRate q)).sum ≤
        (xs.length : ENNReal) * (2 * BlindCore.risk) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * (2 * BlindCore.risk))]
      exact add_le_add (one_call_rates q) ih
  exact (sum_le qs).trans (mul_le_mul' (by exact_mod_cast budget) le_rfl)

theorem trace_risk_bound {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q)
    (key advance coverage binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map advanceRate).sum))
    (hr : Pr[coverage | p] ≤ expectedValue p (fun z => ((qs z).map coverageRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map bindingRate).sum)) :
    Pr[fun z => ((key z ∨ advance z) ∨ coverage z) ∨ binding z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ coverage z | p] + Pr[binding | p] :=
      probEvent_or_le _ _ _
    _ ≤ (Pr[fun z => key z ∨ advance z | p] + Pr[coverage | p]) + Pr[binding | p] :=
      add_le_add (probEvent_or_le _ _ _) le_rfl
    _ ≤ (Pr[key | p] + Pr[advance | p]) + Pr[coverage | p] + Pr[binding | p] :=
      add_le_add (add_le_add (probEvent_or_le _ _ _) le_rfl) le_rfl
    _ ≤ _ := by
      refine (add_le_add (add_le_add (add_le_add hk ha) hr) hb).trans ?_
      simp only [← expectedValue_add]
      refine (expectedValue_mono_of_support (fun z hz => trace_budget (qs z) Q (bounded z hz))).trans_eq ?_
      have total : (∑' z : α, Pr[= z | p]) = 1 := by simp
      rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

end ShrincsGolfCandidate.V3.Security
