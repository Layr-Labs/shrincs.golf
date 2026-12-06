import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindBoundPrm
import ShrincsGolfCandidate.Cubic3S.Security.Proj.R97Refined
import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Cubic3S.Scheme

/-!
# Cubic3S Track S4: `H_msg` Projection & `IdealSecure` Core (`Proj/BlindBoundCore.lean`)

Port of the `BB2899` section of `Bgs4/Ext2899/BlindBound2899Core.lean` onto `Cubic3S`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.BB

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolf ShrincsGolfCandidate.Cubic3S ShrincsGolfCandidate.Cubic3S.Codebook ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.R97 (Prm Adv ind MaxFormHyp DetFMHyp Cov2Hyp detBad detGame ev_const)
open ShrincsGolfCandidate.Lib.R97.Refined (r97Cost mixture_r97Cost_le detBad_le_r97Cost)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ### 5. The `H_msg` projection of a 2,899 B adversary onto `R97.Adv` -/

/-- Recognize an `H_msg` query `wireHMsg R msg` and recover `(R, msg)`. The decision is made with
    `Classical.propDecidable` explicitly: the `Fintype` instance for `∃ p : BitVec 97 × BitVec 256, …` would
    otherwise be selected and any reduction of `hmsgOf q` would enumerate `2^353` candidates. -/
noncomputable def hmsgOf (q : Query) : Option (RVal × Message) :=
  @dite _ (∃ p : RVal × Message, q = Wire.wireHMsg p.1 p.2) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

theorem hmsgOf_wireHMsg (r : RVal) (m : Message) : hmsgOf (Wire.wireHMsg r m) = some (r, m) := by
  have h : ∃ p : RVal × Message, Wire.wireHMsg r m = Wire.wireHMsg p.1 p.2 := ⟨(r, m), rfl⟩
  unfold hmsgOf
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Wire.wireHMsg_inj h.choose_spec
  exact congrArg some (Prod.ext h1.symm h2.symm)

theorem hmsgOf_eq_some {q : Query} {r : RVal} {m : Message} (h : hmsgOf q = some (r, m)) :
    q = Wire.wireHMsg r m := by
  unfold hmsgOf at h
  by_cases hq : ∃ p : RVal × Message, q = Wire.wireHMsg p.1 p.2
  · rw [dif_pos hq] at h
    have hc : hq.choose = (r, m) := Option.some.inj h
    have hs := hq.choose_spec
    rw [hc] at hs
    exact hs
  · rw [dif_neg hq] at h
    exact absurd h (by simp)

theorem hmsgOf_eq_none {q : Query} (h : hmsgOf q = none) (r : RVal) (m : Message) :
    q ≠ Wire.wireHMsg r m := by
  rintro rfl
  rw [hmsgOf_wireHMsg] at h
  exact absurd h (by simp)

/-- One point of the adversary's mixture: everything it sees besides the R97 transcript, fixed in advance.
    In the eager detached game these are: the coins, the eager table of non-`H_msg` answers, the residual
    fiber of each `H_msg` answer (its full 256 bits given the decoded content, `decodeHMsgEquiv`), and the
    signature as a function of the signer's `(R_acc, digest)` (`signFromSecrets`). -/
structure Env where
  /-- the `i`-th coin answer -/
  coin : ℕ → (n : ℕ) → unifSpec.Range n
  /-- answers to non-`H_msg` hash queries -/
  hash : Query → BitVec 256
  /-- the full `H_msg` answer at `(R, msg)` given its decoded content -/
  hmsg : RVal → Message → Option HMsgOut → BitVec 256
  /-- the signing-oracle output given the signer's `(R_acc, digest)` (`none`: no accepted point) -/
  sig : Message → Option (RVal × HMsgOut) → Option (Bytes cubicSizes.signature)

/-- The signing log kept by the projection (for the replay check). -/
abbrev SLog : Type := List (Message × Option (Bytes cubicSizes.signature))

/-- One projection step on a query `q` of the adversary, given the projection `recur` of each continuation:
    a coin is read from `E` (free), `H_msg(R, msg)` becomes `.hq (ofR R) msg`, every other hash query
    becomes `.other`, and a signing query becomes `.sign msg` (the signature is read from `E` and logged). -/
noncomputable def projStep {α : Type} (E : Env) (q : (World + SigningSpec cubicSizes).Domain)
    (recur : (World + SigningSpec cubicSizes).Range q → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (i : ℕ) (lg : SLog) (k : α → ℕ → SLog → Adv G97 Message HMsgOut) : Adv G97 Message HMsgOut :=
  match q, recur with
  | .inl (.inl n), recur => recur (E.coin i n) (i + 1) lg k
  | .inl (.inr hq), recur =>
      match hmsgOf hq with
      | some (r, m) => .hq (ofR r) m (fun a => recur (E.hmsg r m a) i lg k)
      | none => .other (recur (E.hash hq) i lg k)
  | .inr msg, recur => .sign msg (fun o =>
      recur (E.sig msg (o.map fun p => (toR p.1, p.2))) i
        (lg ++ [(msg, E.sig msg (o.map fun p => (toR p.1, p.2)))]) k)

/-- Project an adversary computation (`projStep` at every query). -/
noncomputable def projComp {α : Type} (E : Env) :
    OracleComp (World + SigningSpec cubicSizes) α → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut :=
  OracleComp.construct
    (fun a i lg k => k a i lg)
    (fun q _ recur => projStep E q recur)

/-- One verifier projection step (hash queries only). -/
noncomputable def projHashStep {β : Type} (E : Env) (q : Query)
    (recur : BitVec 256 → (β → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (k : β → Adv G97 Message HMsgOut) : Adv G97 Message HMsgOut :=
  match hmsgOf q with
  | some (r, m) => .hq (ofR r) m (fun a => recur (E.hmsg r m a) k)
  | none => .other (recur (E.hash q) k)

/-- The same projection for a hash-only computation (the final verification). -/
noncomputable def projHash {β : Type} (E : Env) :
    OracleComp HashSpec β → (β → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut :=
  OracleComp.construct
    (fun b k => k b)
    (fun q _ recur => projHashStep E q recur)

/-- **The `H_msg` adversary projection.** The R97 adversary induced by a 2,899 B adversary `adv` at one
    point `(E, pk)` of the mixture: the interaction `adv pk` followed, for a non-replayed forgery, by its
    verification `verifyIdeal`. R97's `run` charges one unit per hash and signing query and one signing
    unit per signature, exactly the budget of the trimmed game (`Q` total, `L = 2^40` signatures). -/
noncomputable def toR97Adv (E : Env) (pk : PublicKey) (adv : Adversary cubicSizes) :
    Adv G97 Message HMsgOut :=
  projComp E (adv pk) 0 [] (fun final _ lg =>
    match final with
    | none => .done
    | some forgery =>
        if (forgery.message, some forgery.signature) ∈ lg then .done
        else projHash E (Scheme.verifyIdeal (forgery.message, pk, forgery.signature)) (fun _ => .done))

@[simp] theorem projComp_pure {α : Type} (E : Env) (a : α) (i : ℕ) (lg : SLog)
    (k : α → ℕ → SLog → Adv G97 Message HMsgOut) : projComp E (pure a) i lg k = k a i lg :=
  rfl

/-- General query equation. -/
theorem projComp_query {α : Type} (E : Env) (q : (World + SigningSpec cubicSizes).Domain)
    (oa : (World + SigningSpec cubicSizes).Range q → OracleComp (World + SigningSpec cubicSizes) α) :
    projComp E ((liftM (OracleSpec.query (spec := World + SigningSpec cubicSizes) q) :
        OracleComp (World + SigningSpec cubicSizes) _) >>= oa) =
      projStep E q (fun u => projComp E (oa u)) :=
  rfl

theorem projStep_coin {α : Type} (E : Env) (n : ℕ)
    (recur : (World + SigningSpec cubicSizes).Range (.inl (.inl n)) → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (i : ℕ) (lg : SLog) (k : α → ℕ → SLog → Adv G97 Message HMsgOut) :
    projStep E (.inl (.inl n)) recur i lg k = recur (E.coin i n) (i + 1) lg k :=
  rfl

/-- An adversary `H_msg(R, msg)` query is an R97 `H_msg` query at `(ofR R, msg)`. -/
theorem projStep_hmsg {α : Type} (E : Env) (hq : Query) {r : RVal} {m : Message} (h : hmsgOf hq = some (r, m))
    (recur : (World + SigningSpec cubicSizes).Range (.inl (.inr hq)) → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (i : ℕ) (lg : SLog) (k : α → ℕ → SLog → Adv G97 Message HMsgOut) :
    projStep E (.inl (.inr hq)) recur i lg k = .hq (ofR r) m (fun a => recur (E.hmsg r m a) i lg k) := by
  simp only [projStep, h]

/-- Every non-`H_msg` hash query (`PRF`, `PRF_msg`, `H_wots`, circuit) is an R97 `other` step. -/
theorem projStep_other {α : Type} (E : Env) (hq : Query) (h : hmsgOf hq = none)
    (recur : (World + SigningSpec cubicSizes).Range (.inl (.inr hq)) → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (i : ℕ) (lg : SLog) (k : α → ℕ → SLog → Adv G97 Message HMsgOut) :
    projStep E (.inl (.inr hq)) recur i lg k = .other (recur (E.hash hq) i lg k) := by
  simp only [projStep, h]

/-- A signing query is an R97 signing query; the signature is read from `E` and logged. -/
theorem projStep_sign {α : Type} (E : Env) (msg : Message)
    (recur : (World + SigningSpec cubicSizes).Range (.inr msg) → ℕ → SLog →
      (α → ℕ → SLog → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (i : ℕ) (lg : SLog) (k : α → ℕ → SLog → Adv G97 Message HMsgOut) :
    projStep E (.inr msg) recur i lg k =
      .sign msg (fun o => recur (E.sig msg (o.map fun p => (toR p.1, p.2))) i
        (lg ++ [(msg, E.sig msg (o.map fun p => (toR p.1, p.2)))]) k) :=
  rfl

@[simp] theorem projHash_pure {β : Type} (E : Env) (b : β) (k : β → Adv G97 Message HMsgOut) :
    projHash E (pure b) k = k b :=
  rfl

theorem projHash_query {β : Type} (E : Env) (q : Query) (oa : BitVec 256 → OracleComp HashSpec β) :
    projHash E ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= oa) =
      projHashStep E q (fun u => projHash E (oa u)) :=
  rfl

/-- A verifier `H_msg(R, msg)` query is an R97 `H_msg` query at `(ofR R, msg)`. -/
theorem projHashStep_hmsg {β : Type} (E : Env) (r : RVal) (m : Message)
    (recur : BitVec 256 → (β → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (k : β → Adv G97 Message HMsgOut) :
    projHashStep E (Wire.wireHMsg r m) recur k = .hq (ofR r) m (fun a => recur (E.hmsg r m a) k) := by
  unfold projHashStep
  rw [hmsgOf_wireHMsg]

/-- Every non-`H_msg` verifier query is an R97 `other` step. -/
theorem projHashStep_other {β : Type} (E : Env) (q : Query) (h : hmsgOf q = none)
    (recur : BitVec 256 → (β → Adv G97 Message HMsgOut) → Adv G97 Message HMsgOut)
    (k : β → Adv G97 Message HMsgOut) :
    projHashStep E q recur k = .other (recur (E.hash q) k) := by
  unfold projHashStep
  rw [h]

/-! ### 6. The plug-in hypotheses and the final theorems

Everything below is parameterized by the coverage predicate `covered` (monotone in the list, `hmono`).
Instances: EXT-8's `cov2899 = Circuit.bgsDigestCovered` (`cov2899_mono`) or EXT-13's true predicate
`BlindGame2899.bgsDigestCoveredGT` (`fun _ _ _ h c => coveredGT_mono h c`). -/

section Plug

variable (covered : List HMsgOut → HMsgOut → Prop)

/-- The 2,899 B R97 cost of one projected adversary (`Q` total queries, signing budget `L = 2^40`). -/
noncomputable abbrev cost2899 (adv : Adv G97 Message HMsgOut) (Q : ℕ) : ℝ≥0∞ :=
  r97Cost P2899 covered c2899 adv Q L2899

/-- The EUF-CMA success probability within `Q` queries (the left-hand side of `IdealSecure`). -/
noncomputable def winProb (adv : Adversary cubicSizes) (Q : ℕ) : ℝ≥0∞ :=
  Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsGolfCandidate.Lib.FiniteTable.experiment Scheme.idealProgram adv]

/-- **`hTrim` (EXT-15B).** The trimmed real game is dominated by a mixture of R97 adversaries, charged
    with the `H_msg` failure plus `c_2899` per non-`H_msg` query. This is what `real_le_trimmed` (EXT-13),
    the 2,899 B `trimmed_le_blind` (EXT-15B) and the blind potential's per-tag rows (`perTag_le_c2899`)
    combine into. Only `1 ≤ Q ≤ 2^127` is needed (larger `Q` is trivial). -/
def TrimHyp : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message HMsgOut),
      winProb adv Q ≤ expectedValue μ (fun ω => cost2899 covered (A ω) Q)

/-- `hTrim` with the mixture taken through the explicit projection `toR97Adv`. -/
def TrimHypProj : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (E : Ω → Env) (pk : Ω → PublicKey),
      winProb adv Q ≤ expectedValue μ (fun ω => cost2899 covered (toR97Adv (E ω) (pk ω) adv) Q)

/-- `hTrim` in EXT-10's event form (`Pr[detBad]` with the `c_2899` coin). It implies `TrimHyp`. -/
def TrimHypEvent : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv G97 Message HMsgOut),
      winProb adv Q ≤ expectedValue μ (fun ω => Pr[detBad covered | detGame P2899 (A ω) Q L2899])

theorem trimHyp_of_proj (h : TrimHypProj covered) : TrimHyp covered := fun adv Q h1 h2 =>
  let ⟨Ω, μ, E, pk, hle⟩ := h adv Q h1 h2
  ⟨Ω, μ, fun ω => toR97Adv (E ω) (pk ω) adv, hle⟩

theorem trimHyp_of_event (h : TrimHypEvent covered) : TrimHyp covered := fun adv Q h1 h2 =>
  let ⟨Ω, μ, A, hle⟩ := h adv Q h1 h2
  ⟨Ω, μ, A, hle.trans (expectedValue_mono _ fun ω =>
    detBad_le_r97Cost P2899 covered (A ω) Q L2899 hoth2899)⟩

/-- **O5, `Q`-free form.** One numeric inequality at `Q = 1` scale gives EXT-10's arithmetic for every
    `1 ≤ Q`, with `θ = t / Q`: `Q·B + τ + θ(Qq + Q²q²) + θ⁻¹m₂ ≤ Q·(B + τ + t·q(1+q) + t⁻¹m₂)`. -/
theorem o5_of_uniform {B q m₂ t : ℝ≥0∞} (Q : ℕ) (hQ1 : 1 ≤ Q) (ht0 : t ≠ 0) (htt : t ≠ ⊤)
    (hO5 : B + ENNReal.ofReal (Real.exp (-255)) + t * (q * (1 + q)) + t⁻¹ * m₂ ≤ ((2 : ℝ≥0∞) ^ 127)⁻¹) :
    t / Q ≠ 0 ∧ t / Q ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (t / Q * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + (t / Q)⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have hQ0 : (Q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hQt : (Q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Q
  have hQ1' : (1 : ℝ≥0∞) ≤ Q := by exact_mod_cast hQ1
  refine ⟨ENNReal.div_ne_zero.mpr ⟨ht0, hQt⟩, ENNReal.div_ne_top htt hQ0, ?_⟩
  set τ := ENNReal.ofReal (Real.exp (-255))
  have h1 : t / Q * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) = t * q + (Q : ℝ≥0∞) * (t * q ^ 2) := by
    have hTQ : t / Q * Q = t := ENNReal.div_mul_cancel hQ0 hQt
    calc t / Q * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) = (t / Q * Q) * (q + Q * q ^ 2) := by ring
      _ = t * q + (Q : ℝ≥0∞) * (t * q ^ 2) := by rw [hTQ]; ring
  have h2 : (t / Q)⁻¹ * m₂ = (Q : ℝ≥0∞) * (t⁻¹ * m₂) := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ht0) (Or.inl htt), inv_inv]; ring
  rw [h1, h2]
  have hτ : τ ≤ (Q : ℝ≥0∞) * τ := le_mul_of_one_le_left (by positivity) hQ1'
  have htq : t * q ≤ (Q : ℝ≥0∞) * (t * q) := le_mul_of_one_le_left (by positivity) hQ1'
  calc (Q : ℝ≥0∞) * B + τ + (t * q + (Q : ℝ≥0∞) * (t * q ^ 2) + (Q : ℝ≥0∞) * (t⁻¹ * m₂))
      ≤ (Q : ℝ≥0∞) * B + (Q : ℝ≥0∞) * τ +
          ((Q : ℝ≥0∞) * (t * q) + (Q : ℝ≥0∞) * (t * q ^ 2) + (Q : ℝ≥0∞) * (t⁻¹ * m₂)) :=
        add_le_add (add_le_add le_rfl hτ) (add_le_add (add_le_add htq le_rfl) le_rfl)
    _ = (Q : ℝ≥0∞) * (B + τ + t * (q * (1 + q)) + t⁻¹ * m₂) := by ring
    _ ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 127)⁻¹ := mul_le_mul' le_rfl hO5
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := (div_eq_mul_inv _ _).symm

variable {covered}

/-- **`blind_bound_2899_core`.** For any mixture of projected R97 adversaries at `P2899`, the averaged
    cost is `≤ Q / 2^127`, from EXT-12's `MaxFormHyp`/`Cov2Hyp` at `c_2899` and load `2^40 + 2^31 + 2^20`,
    EXT-14's `DetFMHyp` on the support, the rate bound `q ≤ 2⁻⁹⁶` and EXT-10's arithmetic `hO5`. -/
theorem blind_bound_2899_core
    (hmono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {Ω : Type} (μ : ProbComp Ω) (A : Ω → Adv G97 Message HMsgOut) (Q : ℕ)
    (hQ : Q ≤ 2 ^ 127) {B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ ω ∈ support μ, DetFMHyp P2899 (A ω) Q L2899 q) (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (hO5 : (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    expectedValue μ (fun ω => cost2899 covered (A ω) Q) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  (mixture_r97Cost_le μ (fun _ => P2899) covered hmono A Q L2899 (fun _ _ => hMF) hFM
    (q_ne_top_of_le hq) (Qq_le hQ hq) (fun _ _ => hC2) θ hθ0 hθt).trans hO5

/-- `blind_bound_2899_core` composed with one instance of `hTrim`. -/
theorem blind_bound_2899
    (hmono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adversary cubicSizes) (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    {Ω : Type} (μ : ProbComp Ω) (A : Ω → Adv G97 Message HMsgOut)
    (hTrim : winProb adv Q ≤ expectedValue μ (fun ω => cost2899 covered (A ω) Q)) {B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ ω ∈ support μ, DetFMHyp P2899 (A ω) Q L2899 q) (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (hO5 : (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    winProb adv Q ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  hTrim.trans (blind_bound_2899_core hmono μ A Q hQ hMF hC2 hFM hq θ hθ0 hθt hO5)

/-- `Pr[·] ≤ 1 ≤ Q/2^127` once `Q ≥ 2^127`. -/
theorem winProb_le_of_large (adv : Adversary cubicSizes) (Q : ℕ) (hbig : 2 ^ 127 ≤ Q) :
    winProb adv Q ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine probEvent_le_one.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
  exact_mod_cast hbig

/-- **`ideal_secure_of_hypotheses`** — `Certificate.lean`'s `ideal_secure` from the plug-in hypotheses:
    * `hmono` (monotone `covered`, e.g. `coveredGT_mono` for EXT-13's `bgsDigestCoveredGT`);
    * `hTrim` (EXT-15B, `TrimHyp covered`);
    * `hMF`, `hC2` (EXT-12/16: `MaxFormHyp`, `Cov2Hyp` at `P2899`, `covered`, `c_2899`, load `2^40 + 2^31 + 2^20`);
    * `hFM` (EXT-14: `DetFMHyp` for every R97 adversary and `Q ≤ 2^127`, rate `q ≤ 2⁻⁹⁶`);
    * `hO5` (EXT-12/16: EXT-10's arithmetic for each `1 ≤ Q ≤ 2^127`, some `θ`). -/
theorem ideal_secure_of_hypotheses
    (hmono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {B q m₂ : ℝ≥0∞}
    (hTrim : TrimHyp covered)
    (hMF : MaxFormHyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ (adv : Adv G97 Message HMsgOut) (Q : ℕ), Q ≤ 2 ^ 127 → DetFMHyp P2899 adv Q L2899 q)
    (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (hO5 : ∀ Q : ℕ, 1 ≤ Q → Q ≤ 2 ^ 127 → ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    ShrincsGolfCandidate.Lib.FiniteTable.IdealSecure (sizes := cubicSizes) Scheme.idealProgram := by
  intro adv Q hQ
  show winProb adv Q ≤ (Q : ℝ≥0∞) / 2 ^ 127
  by_cases hbig : 2 ^ 127 ≤ Q
  · exact winProb_le_of_large adv Q hbig
  · have hQle : Q ≤ 2 ^ 127 := by omega
    obtain ⟨Ω, μ, A, hle⟩ := hTrim adv Q hQ hQle
    obtain ⟨θ, hθ0, hθt, harith⟩ := hO5 Q hQ hQle
    exact blind_bound_2899 hmono adv Q hQle μ A hle hMF hC2 (fun ω _ => hFM (A ω) Q hQle) hq θ hθ0 hθt
      harith

/-- The same with the `Q`-free O5 inequality (`θ = t / Q`). -/
theorem ideal_secure_of_hypotheses'
    (hmono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {B q m₂ t : ℝ≥0∞}
    (hTrim : TrimHyp covered)
    (hMF : MaxFormHyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ (adv : Adv G97 Message HMsgOut) (Q : ℕ), Q ≤ 2 ^ 127 → DetFMHyp P2899 adv Q L2899 q)
    (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹) (ht0 : t ≠ 0) (htt : t ≠ ⊤)
    (hO5 : B + ENNReal.ofReal (Real.exp (-255)) + t * (q * (1 + q)) + t⁻¹ * m₂ ≤ ((2 : ℝ≥0∞) ^ 127)⁻¹) :
    ShrincsGolfCandidate.Lib.FiniteTable.IdealSecure (sizes := cubicSizes) Scheme.idealProgram :=
  ideal_secure_of_hypotheses hmono hTrim hMF hC2 hFM hq fun Q hQ1 _ =>
    ⟨t / Q, o5_of_uniform Q hQ1 ht0 htt hO5⟩

variable (covered)

/-- **Parameter-family form** (e.g. path-rejection-aware `prm2899 acc dist` per mixture point): `hTrim`
    supplies, per `(adv, Q)`, a mixture of `(P ω, A ω)` together with the EXT-12/EXT-14 hypotheses on its
    support, all at the same constants `B`, `m₂`, `q`. -/
def TrimHypFamily (B m₂ q : ℝ≥0∞) : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (P : Ω → Prm G97 HMsgOut) (A : Ω → Adv G97 Message HMsgOut),
      winProb adv Q ≤ expectedValue μ (fun ω => r97Cost (P ω) covered c2899 (A ω) Q L2899) ∧
      ∀ ω ∈ support μ, MaxFormHyp (P ω) covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B ∧
        Cov2Hyp (P ω) covered L2899 (2 ^ 31 + 2 ^ 20) m₂ ∧ DetFMHyp (P ω) (A ω) Q L2899 q

variable {covered}

theorem ideal_secure_of_family
    (hmono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {B q m₂ : ℝ≥0∞}
    (hTrim : TrimHypFamily covered B m₂ q) (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (hO5 : ∀ Q : ℕ, 1 ≤ Q → Q ≤ 2 ^ 127 → ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    ShrincsGolfCandidate.Lib.FiniteTable.IdealSecure (sizes := cubicSizes) Scheme.idealProgram := by
  intro adv Q hQ
  show winProb adv Q ≤ (Q : ℝ≥0∞) / 2 ^ 127
  by_cases hbig : 2 ^ 127 ≤ Q
  · exact winProb_le_of_large adv Q hbig
  · have hQle : Q ≤ 2 ^ 127 := by omega
    obtain ⟨Ω, μ, P, A, hle, hyps⟩ := hTrim adv Q hQ hQle
    obtain ⟨θ, hθ0, hθt, harith⟩ := hO5 Q hQ hQle
    exact hle.trans ((mixture_r97Cost_le μ P covered hmono A Q L2899
      (fun ω hω => (hyps ω hω).1) (fun ω hω => (hyps ω hω).2.2) (q_ne_top_of_le hq) (Qq_le hQle hq)
      (fun ω hω => (hyps ω hω).2.1) θ hθ0 hθt).trans harith)

/-- The constant family is the plain `TrimHyp` case. -/
theorem trimHypFamily_of_trimHyp {B q m₂ : ℝ≥0∞} (hTrim : TrimHyp covered)
    (hMF : MaxFormHyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 covered L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ (adv : Adv G97 Message HMsgOut) (Q : ℕ), Q ≤ 2 ^ 127 → DetFMHyp P2899 adv Q L2899 q) :
    TrimHypFamily covered B m₂ q := fun adv Q h1 h2 =>
  let ⟨Ω, μ, A, hle⟩ := hTrim adv Q h1 h2
  ⟨Ω, μ, fun _ => P2899, A, hle, fun ω _ => ⟨hMF, hC2, hFM (A ω) Q h2⟩⟩

end Plug

/-- EXT-8's `cov2899` instance of `ideal_secure_of_hypotheses'` (for reference; the true 2,899 B forgery
    predicate is EXT-13's `bgsDigestCoveredGT`, which plugs in the same way with `coveredGT_mono`). -/
theorem ideal_secure_of_hypotheses_cov2899 {B q m₂ t : ℝ≥0∞}
    (hTrim : TrimHyp cov2899)
    (hMF : MaxFormHyp P2899 cov2899 L2899 (2 ^ 31 + 2 ^ 20) c2899 B)
    (hC2 : Cov2Hyp P2899 cov2899 L2899 (2 ^ 31 + 2 ^ 20) m₂)
    (hFM : ∀ (adv : Adv G97 Message HMsgOut) (Q : ℕ), Q ≤ 2 ^ 127 → DetFMHyp P2899 adv Q L2899 q)
    (hq : q ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹) (ht0 : t ≠ 0) (htt : t ≠ ⊤)
    (hO5 : B + ENNReal.ofReal (Real.exp (-255)) + t * (q * (1 + q)) + t⁻¹ * m₂ ≤ ((2 : ℝ≥0∞) ^ 127)⁻¹) :
    ShrincsGolfCandidate.Lib.FiniteTable.IdealSecure (sizes := cubicSizes) Scheme.idealProgram :=
  ideal_secure_of_hypotheses' cov2899_mono hTrim hMF hC2 hFM hq ht0 htt hO5

end ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
