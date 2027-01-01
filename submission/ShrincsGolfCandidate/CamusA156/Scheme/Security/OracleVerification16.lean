-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SecurityTransport
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopMgfFreshFail
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Keygen
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.Upstream.VerifyTerminalBase
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
section
noncomputable section
namespace A156.Yukon
open A156.Flow A156.Trace A156.Paid A156.Port
open A156.Frozen (verifier)
open ShrincsGolf OracleComp
attribute [local irreducible] Frozen.Wire.pack verifier Shared.works Shared.worlds
 evalWithAnswerFn Submission.everyMessageSucceeds
theorem submitted_restrict {i : Implementation} (ok : Matches i) (sk : SecretKey)
    (z h : Hash) :
    evalWithAnswerFn (Support.restrict z (Shared.cells Frozen.Wire.pack sk verifier) h)
      ((submitted i).everyMessageSucceeds sk) =
    evalWithAnswerFn h ((submitted i).everyMessageSucceeds sk):=by
  apply Bool.eq_iff_iff.mpr
  rw [all_transport ok,all_transport ok]
  exact Shared.restrict_works _ _ _ _ _
theorem submitted_count {i : Implementation} (ok : Matches i) (sk : SecretKey) (z : Hash) :
    let xs:=Shared.worlds Frozen.Wire.pack sk verifier z
    2^132 * Frequency.mass xs
      (fun h=>evalWithAnswerFn h ((submitted i).everyMessageSucceeds sk)=false) ≤ xs.length:=by
  dsimp only
  rw [on_supported_tables ok]
  exact Virtual.frozen_strong sk z
end A156.Yukon
end
end
section
noncomputable section
namespace A156.Yukon
open A156.Frozen (verifier)
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
attribute [local irreducible] Frozen.Wire.pack verifier Shared.works
 evalWithAnswerFn Submission.everyMessageSucceeds
theorem submitted_support {i : Implementation} (ok : Matches i) (sk : SecretKey) (z : Hash) :
    Eager.supported (Shared.cells Frozen.Wire.pack sk verifier)
      (fun g=>evalWithAnswerFn g ((submitted i).everyMessageSucceeds sk)=false) :=
  Eager.supported_of_restrict _ (fun b=>b=false) _ z (submitted_restrict ok sk z)
theorem submitted_dyadic {i : Implementation} (ok : Matches i) (sk : SecretKey)
    (z : Hash) (k : Nat) (hk : k ≤ 132) :
    Pr[= false | withRandomOracle ((submitted i).everyMessageSucceeds sk)] ≤ 1/2^k:=by
  rw [← probEvent_eq_eq_probOutput]
  exact Eager.limit _ (fun b=>b=false) _ z k (submitted_support ok sk z)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
      (submitted_count ok sk z))
theorem complete_of_matches {i : Implementation} (ok : Matches i) :
    (submitted i).Completeness:=by
  intro sk
  have small : Pr[= false | withRandomOracle ((submitted i).everyMessageSucceeds sk)] ≤
      FAILURE:=submitted_dyadic ok sk (fun _=>0) 128 (by decide)
  apply tsub_le_iff_right.mpr
  rw [← Eager.complementary ((submitted i).everyMessageSucceeds sk)]
  exact add_le_add le_rfl small
end A156.Yukon
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.Trace
open A156.Frozen (Wire.pack generate signFull verifier)
open A156.Paid (blocks)
open A156.P2 (TARGET_MGF zSignHi zKeyHi)
open A156.P2.Hard (shared_generate_budget shared_honest_signFull_budget
 FrozenKeygenPremises1 FrozenSignerStochasticPremises)
attribute [local irreducible] play generate signFull verifier Frozen.Wire.pack
def cells (sk : SecretKey):=Shared.cells Frozen.Wire.pack sk verifier
def keyBlocks (sk : SecretKey) (h : W):=blocks (play h (generate sk)).1
def signBlocks (sk : SecretKey) (m : Message) (h : W) :=
 blocks (play h (signFull Frozen.Wire.pack sk m)).1
def KeyTable (sk : SecretKey) (z : W) : Prop :=
 mgfLe zKeyHi (generate sk) (Shared.worlds Frozen.Wire.pack sk verifier z) TARGET_MGF
def SignTable (sk : SecretKey) (m : Message) (z : W) : Prop :=
 mgfLe zSignHi (signFull Frozen.Wire.pack sk m)
  (Shared.worlds Frozen.Wire.pack sk verifier z) TARGET_MGF
theorem positive (sk : SecretKey) (z : W) : 0 < (allTables z (cells sk)).length :=
 not_empty _ _
theorem key_table (sk : SecretKey) (z : W) (P : FrozenKeygenPremises1 sk) :
  KeyTable sk z:=shared_generate_budget Frozen.Wire.pack sk verifier z P
theorem sign_table (sk : SecretKey) (m : Message) (z : W)
  (P : FrozenSignerStochasticPremises sk m) : SignTable sk m z:=by
 have full:=shared_honest_signFull_budget Frozen.Wire.pack sk m verifier z P (fun _=>true)
 simp only [if_true] at full
 exact full
theorem dep_of_restrict {A : Type} (S : List Query) (t : W→ A)
    (h : ∀ g : W,t (Support.restrict (fun _=>0) S g)=t g) : DependsOnlyOn S t:=by
  intro g g' same
  have eq : Support.restrict (fun _ => 0) S g' = Support.restrict (fun _ => 0) S g := by
    funext q
    unfold Support.restrict
    by_cases hq : q ∈ S
    · rw [if_pos hq,if_pos hq,same q hq]
    · rw [if_neg hq,if_neg hq]
  exact (h g').symm.trans ((congrArg t eq).trans (h g))
theorem key_dep (sk : SecretKey) : DependsOnlyOn (cells sk) (keyBlocks sk):=by
 apply dep_of_restrict
 intro g
 exact congrArg (fun t=>blocks t.1) (Shared.all_logs Frozen.Wire.pack sk verifier
  (fun _=>0) g).2.1
theorem sign_dep (sk : SecretKey) (m : Message) :
  DependsOnlyOn (cells sk) (signBlocks sk m):=by
 apply dep_of_restrict
 intro g
 exact congrArg (fun t=>blocks t.1) ((Shared.all_logs Frozen.Wire.pack sk verifier
  (fun _=>0) g).2.2.1 m)
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.P2 (zKeyHi zSignHi zKeyHi_nonneg zSignHi_nonneg TARGET_MGF)
open A156.P2.Hard (FrozenKeygenPremises1 FrozenSignerStochasticPremises)
open A156.Yukon (Matches Implementation submitted real_cost)
attribute [local irreducible] A156.Trace.play A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.signFull A156.Frozen.generate evalWithAnswerFn Submission.honest
theorem single (sk : SecretKey) (z : W) (p : OracleComp HashSpec HonestResult)
   (program : Program) (budget : Nat) (f : W→ Nat)
   (same : ∀ h : Hash,(evalWithAnswerFn h p).compressions program=f h)
   (rate : Rat) (nonneg : 0 ≤ rate)
   (weight : ∀ n,charge budget n ≤ up (rate^n))
   (dep : DependsOnlyOn (cells sk) f)
   (cap : ratSum (allTables z (cells sk)) (fun g=>rate ^ f g) ≤
     (TARGET_MGF : Rat) * ((allTables z (cells sk)).length : Rat)) :
   expectedValue (withRandomOracle p) (fun r=>charge budget (r.compressions program))
     ≤ (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER:=by
 rw [← target]
 apply oracle_bound p _ (cells sk) z (fun g=>rate ^ f g) TARGET_MGF
   (fun _=>pow_nonneg nonneg _) _ _ cap
 · intro g h eq
   exact congrArg (fun n=>rate ^ n) (dep g h eq)
 · intro h
   rw [same h]
   exact weight _
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.Frequency A156.Eager
theorem histogram {A B : Type} (xs : List A) (r : A→ B) (w : B→ ℝ≥0∞) :
    (∑' b, (mass xs (fun x => r x = b) : ℝ≥0∞) * w b) = (xs.map fun x => w (r x)).sum := by
  let : DecidableEq B:=Classical.typeDecidableEq B
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih =>
    have step (b : B) :
        (mass (x::xs) (fun y=>r y=b) : ℝ≥0∞) * w b =
         (if r x=b then w b else 0) + (mass xs (fun y=>r y=b) : ℝ≥0∞) * w b:=by
      by_cases hb : r x=b
      · simp [mass,hb,add_mul,add_comm]
      · simp [mass,hb]
    simp_rw [step]
    rw [ENNReal.tsum_add,ih,tsum_ite_eq']
    simp
theorem exact_mean {B : Type} (p : OracleComp HashSpec B) (S : List Query)
    (z : W) (r : W→ B) (dep : DependsOnlyOn S r)
    (same : ∀ h,evalWithAnswerFn h p=r h) (w : B→ ℝ≥0∞) :
    expectedValue (withRandomOracle p) w =
      ((allTables z S).map (fun g=>w (r g))).sum / ((allTables z S).length : ℝ≥0∞):=by
  have pmf (x : B) : Pr[= x | withRandomOracle p] =
      (mass (allTables z S) (fun g=>r g=x) : ℝ≥0∞) / ((allTables z S).length : ℝ≥0∞):=by
    rw [← probEvent_eq_eq_probOutput,event_eq p _ S z]
    · simp only [same]
    · intro g h eq
      dsimp only
      rw [same,same,dep g h eq]
  rw [expectedValue_def,← histogram _ r w,ENNReal.div_eq_inv_mul,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  rw [pmf,ENNReal.div_eq_inv_mul,mul_assoc]
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.Flow (Job verify inspectBytes)
open A156.Trace (play)
open A156.Frozen (generate signFull verifier honest_verify accepted_cost)
open A156.Paid (blocks)
open A156.Yukon (Matches submitted Implementation real_cost)
open A156.Eager (hQuery)
open A156.P2 (zKeyHi zSignHi)
attribute [local irreducible] Frozen.Wire.pack verifier generate signFull verify
 Submission.honest play
def meter {A : Type} : Job A→ OracleComp HashSpec (Nat × A)
  | .done a=>pure (0,a)
  | .ask q k=>do
    let a ← hQuery q
    let t ← meter (k a)
    pure ((q.1+1)+t.1,t.2)
theorem eval_meter {A : Type} (h : Hash) (t : Job A) :
    evalWithAnswerFn h (meter t)=(blocks (play h t).1,(play h t).2):=by
  induction t with
  | done a=>rw [meter,evalWithAnswerFn_pure,play]; rfl
  | ask q k ih =>
    rw [meter,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,play]
    have eq : evalWithAnswerFn h (hQuery q)=h q:=rfl
    rw [eq,ih]
    rfl
def invoice (passed : Bool) (k s v : Nat) : HonestResult :=
 ⟨passed,fun | .keygen=>k | .sign=>s | .verify=>v⟩
def result (sk : SecretKey) (m : Message) (h : W) : HonestResult :=
 let hit:=(play h (signFull Frozen.Wire.pack sk m)).2.isSome
 invoice hit (keyBlocks sk h) (signBlocks sk m h) (if hit then 2253 else 0)
def charged {K S : Type} (g : Job K) (s : Job (Option S)) (v : K→ S→ Job Bool) :
    OracleComp HashSpec HonestResult:=do
  let k ← meter g
  let r ← meter s
  match r.2 with
  | none=>pure (invoice false k.1 r.1 0)
  | some sig =>
    let t ← meter (v k.2 sig)
    pure (invoice t.2 k.1 r.1 t.1)
attribute [local irreducible] evalWithAnswerFn
theorem eval_charged {K S : Type} (g : Job K) (s : Job (Option S)) (v : K→ S→ Job Bool)
    (h : Hash) (passed : ∀ sig,(play h s).2=some sig→
      (play h (v (play h g).2 sig)).2=true∧blocks (play h (v (play h g).2 sig)).1=2253) :
    evalWithAnswerFn h (charged g s v) =
      invoice (play h s).2.isSome (blocks (play h g).1) (blocks (play h s).1)
        (if (play h s).2.isSome then 2253 else 0):=by
  rw [charged,evalWithAnswerFn_bind,eval_meter,evalWithAnswerFn_bind,eval_meter]
  dsimp only
  cases found : (play h s).2 with
  | none=>rw [evalWithAnswerFn_pure]; rfl
  | some sig =>
    obtain ⟨success,cost⟩:=passed sig found
    rw [evalWithAnswerFn_bind,eval_meter,evalWithAnswerFn_pure]
    dsimp only
    rw [success,cost]
    rfl
def experiment (sk : SecretKey) (m : Message) : OracleComp HashSpec HonestResult :=
 charged (generate sk) (signFull Frozen.Wire.pack sk m) (fun pk=>verify verifier pk m)
theorem eval_experiment (sk : SecretKey) (m : Message) (h : Hash) :
  evalWithAnswerFn h (experiment sk m)=result sk m h:=by
 refine eval_charged (generate sk) (signFull Frozen.Wire.pack sk m)
  (fun pk=>verify verifier pk m) h ?_
 intro sig hit
 have yes:=honest_verify h sk m sig hit
 exact ⟨yes,(accepted_cost h _ _ _ yes).2⟩
theorem eval_implementation {i : Implementation} (ok : Matches i)
    (sk : SecretKey) (m : Message) (h : Hash) :
    evalWithAnswerFn h ((submitted i).honest sk m)=result sk m h:=by
  have hs:=real_cost ok sk h m
  have ext (x y : HonestResult) (ha : x.success=y.success)
      (hb : ∀ p,x.compressions p=y.compressions p) : x=y:=by
    obtain ⟨x1,x2⟩:=x
    obtain ⟨y1,y2⟩:=y
    exact congrArg₂ HonestResult.mk ha (funext hb)
  apply ext _ _ hs.1
  intro p
  cases p
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2
theorem result_dep (sk : SecretKey) (m : Message) :
  DependsOnlyOn (cells sk) (result sk m):=by
 apply dep_of_restrict
 intro g
 obtain ⟨_,gen,sgn,_⟩:=Shared.all_logs Frozen.Wire.pack sk verifier (fun _=>0) g
 unfold result keyBlocks signBlocks cells
 rw [gen,sgn m]
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Support A156.Supply A156.TopSep
open A156.P2 (ratSum ratSum_nonneg ratSum_cons ratSum_nil mgfLe)
open scoped ENNReal Classical
local notation "W" => A156.Window.World
open A156.Flow (Job verify inspectBytes)
open A156.Trace (play)
open A156.Frozen (generate signFull verifier honest_verify accepted_cost)
open A156.Paid (blocks)
open A156.Yukon (Matches submitted Implementation real_cost)
open A156.Eager (hQuery)
open A156.P2 (zKeyHi zSignHi)
attribute [local irreducible] Frozen.Wire.pack verifier generate signFull verify
 Submission.honest evalWithAnswerFn play
def mean (sk : SecretKey) (z : W) (w : HonestResult→ ℝ≥0∞) : ℝ≥0∞ :=
 let xs:=allTables z (cells sk)
 (∑ m : Message,(xs.map (fun g=>w (result sk m g))).sum / (xs.length : ℝ≥0∞)) /
  (Fintype.card Message : ℝ≥0∞)
theorem uniform_law (sk : SecretKey) (z : W) (w : HonestResult→ ℝ≥0∞)
  (p : Message→ OracleComp HashSpec HonestResult)
  (same : ∀ m h,evalWithAnswerFn h (p m)=result sk m h) :
  expectedValue (do
   let m ← ($ᵗ Message : ProbComp Message)
   withRandomOracle (p m)) w=mean sk z w:=by
 rw [expectedValue_bind,expectedValue_def,tsum_fintype,mean]
 rw [ENNReal.div_eq_inv_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro m _
 rw [probOutput_uniformSample,exact_mean _ _ z _ (result_dep sk m) (same m)]
theorem reference_mean (sk : SecretKey) (z : W) (w : HonestResult→ ℝ≥0∞) :
  expectedValue (do
   let m ← ($ᵗ Message : ProbComp Message)
   withRandomOracle (experiment sk m)) w=mean sk z w :=
 uniform_law sk z w _ (eval_experiment sk)
theorem physical_mean {i : Implementation} (ok : Matches i) (sk : SecretKey)
    (z : W) (w : HonestResult→ ℝ≥0∞) :
    expectedValue (do
      let m ← ($ᵗ Message : ProbComp Message)
      withRandomOracle ((submitted i).honest sk m)) w=mean sk z w :=
  uniform_law sk z w _ (eval_implementation ok sk)
def ExactBudgets (z : W) : Prop :=
 ∀ (sk : SecretKey) (program : Program) (budget : Nat),program.budget=some budget→
  mean sk z (fun x=>charge budget (x.compressions program)) ≤
   (2 : ℝ≥0∞)^COMPRESSION_TAIL_PARAMETER
theorem exact_iff {i : Implementation} (ok : Matches i) (z : W) :
    (submitted i).CompressionBudgets ↔ ExactBudgets z:=by
  unfold Submission.CompressionBudgets ExactBudgets charge
  simp only [physical_mean ok _ z]
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
open A156.P2 (zKeyHi zSignHi zKeyHi_nonneg zSignHi_nonneg)
open A156.P2.Hard (FrozenKeygenPremises1 FrozenSignerStochasticPremises)
open A156.Yukon (Matches Implementation submitted)
attribute [local irreducible] A156.Trace.play A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.signFull A156.Frozen.generate evalWithAnswerFn Submission.honest experiment
theorem reference_key (sk : SecretKey)
   (m : Message) (z : Hash) (cap : KeyTable sk z) :
   expectedValue (withRandomOracle (experiment sk m))
     (fun r=>charge BUDGET_KEYGEN (r.compressions .keygen)) ≤
       (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER :=
 single sk z _ .keygen BUDGET_KEYGEN (keyBlocks sk) (fun h => by rw [eval_experiment]; rfl)
   zKeyHi zKeyHi_nonneg key_weight (key_dep sk) cap
theorem reference_sign (sk : SecretKey)
   (m : Message) (z : Hash) (cap : SignTable sk m z) :
   expectedValue (withRandomOracle (experiment sk m))
     (fun r=>charge BUDGET_SIGN (r.compressions .sign)) ≤
       (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER :=
 single sk z _ .sign BUDGET_SIGN (signBlocks sk m) (fun h => by rw [eval_experiment]; rfl)
   zSignHi zSignHi_nonneg sign_weight (sign_dep sk m) cap
theorem reference_of_tables (z : Hash)
  (key : ∀ sk,KeyTable sk z) (sign : ∀ sk m,SignTable sk m z) :
  ExactBudgets z:=by
 intro sk program budget valid
 rw [← reference_mean]
 apply expectedValue_bind_le_of_le
 intro m
 cases program with
 | verify=>cases valid
 | keygen =>
  have eq : BUDGET_KEYGEN=budget:=Option.some.inj valid
  subst budget
  exact reference_key sk m z (key sk)
 | sign =>
  have eq : BUDGET_SIGN=budget:=Option.some.inj valid
  subst budget
  exact reference_sign sk m z (sign sk m)
theorem reference_of_premises (z : Hash)
  (key : ∀ sk,FrozenKeygenPremises1 sk)
  (sign : ∀ sk m,FrozenSignerStochasticPremises sk m) :
  ExactBudgets z :=
 reference_of_tables z (fun sk=>key_table sk z (key sk))
  (fun sk m=>sign_table sk m z (sign sk m))
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.OracleCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
open A156.P2 (zKeyHi zSignHi zKeyHi_nonneg zSignHi_nonneg)
open A156.P2.Hard (FrozenKeygenPremises1 FrozenSignerStochasticPremises)
open A156.Yukon (Matches Implementation submitted)
attribute [local irreducible] A156.Trace.play A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.signFull A156.Frozen.generate evalWithAnswerFn Submission.honest experiment
open A156.Trace (play)
open A156.Frozen (signFull verifier generate)
open A156.Flow (inspectBytes)
open A156.Frequency (mass)
theorem fields (sk : SecretKey) (m : Message) :
   FrozenKeygenPremises1 sk∧FrozenSignerStochasticPremises sk m :=
 ⟨TopMgf.frozenKeygenPremises1_unconditional sk,
  signer_of_top sk m (TopMgf.topMatch_mgf_unconditional sk m)⟩
theorem reference_budgets (z : Hash) : ExactBudgets z :=
 reference_of_premises z (fun sk=>(fields sk 0).1) (fun sk m=>(fields sk m).2)
theorem official {i : Implementation} (ok : Matches i) :
    (submitted i).CompressionBudgets :=
  (exact_iff ok (fun _=>0)).mpr (reference_budgets _)
theorem combined {i : Implementation} (ok : Matches i) :
    (submitted i).Completeness∧(submitted i).CompressionBudgets ∧
      (submitted i).VerificationCompressionLimit :=
  ⟨Yukon.complete_of_matches ok,official ok,Yukon.compression_limit ok⟩
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.HiddenSeed
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling A156.Support A156.Frequency
open A156.Yukon A156.Early.KeyHiding A156.Early.StoppedPrefix
open A156.Early.LoggedForgery A156.Early.CoinsLift A156.Early.SecurityTransport
open scoped BigOperators ENNReal Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob
def worlds (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :=
 prodList (loggedWorlds seed z A Q) (Support.words 128)
theorem positive (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  0 < (worlds z Q A seed).length:=loggedWorlds_prod_nonempty seed z A Q
def win (z : Window.World) (Q : Nat) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
  let W:=worlds z Q A seed
  (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞)
def Needed (z : Window.World) : Prop :=
 ∀ Q : Nat,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
  win z Q A ≤ (Q : ℝ≥0∞) / 2^SECURITY_BITS
end A156.HiddenSeed
end
end
section
namespace A156.Images
open A156.Yukon A156.Port ShrincsGolf OracleComp A156.Trace
attribute [local irreducible] keygenImage verifyImage A156.Port.reference A156.Trace.play
def solo (im : Riscv.Image) : Implementation:=⟨layout,fun _=>im⟩
def Agrees (im : Riscv.Image) (r : Request) :=
 ∀ h : Hash,(Yukon.log h (machineRun (solo im) r),
  (evalWithAnswerFn h (machineRun (solo im) r)).output.map (returned r)) =
  play h (reference r)
def Fast (im : Riscv.Image) (r : Request) : Prop :=
 ∀ h : Hash,(evalWithAnswerFn h (machineRun (solo im) r)).cycles < CYCLE_LIMIT
structure Obligations (k s v : Riscv.Image) : Prop where
 kg : ∀ sk,Agrees k (.keygen sk)
 sg : ∀ sk msg,Agrees s (.sign sk msg)
 vr : ∀ msg pk sig,Agrees v (.verify msg pk sig)
 kgTime : ∀ sk,Fast k (.keygen sk)
 sgTime : ∀ sk msg,Fast s (.sign sk msg)
 vrTime : ∀ h msg pk sig,nonHash (Yukon.check (solo v) h msg pk sig) ≤ 257230
variable {k s v : Riscv.Image}
theorem match_all (f : Obligations k s v) : Matches (impl k s v):=by
 intro h r
 cases r with
 | keygen sk=>exact f.kg sk h
 | sign sk m=>exact f.sg sk m h
 | verify m pk sig=>exact f.vr m pk sig h
end A156.Images
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def start (sk : SecretKey):=initialState (submitted (solo keygenImage)) .keygen sk
theorem start_pc (sk : SecretKey) : (start sk).pc=4096:=by
 simp only [start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
  MachineState.pc_writeBytesAsWords]
 rfl
theorem data_size : keygenImage.data.length=72:=by
 unfold keygenImage unpack
 rw [fields_length]
 decide +kernel
theorem start_sp (sk : SecretKey) : (start sk).getReg .x2=sp:=by
 change (MachineState.setReg _ .x2 (BitVec.ofNat 64 (dataBase keygenImage))).getReg .x2=sp
 unfold dataBase
 rw [data_size]
 rfl
theorem set_same (s : MachineState) (r : Reg) (v : Word) (ok : r ≠ .x0)
   (eq : s.getReg r=v) : s.setReg r v=s:=by
 subst v
 rw [setReg_of_ne _ _ ok]
 apply MachineState.ext' <;> try rfl
 funext i
 change (if i=r then s.getReg r else s.regs i)=s.regs i
 split
 · subst i
   cases r <;> first | contradiction | rfl
 · rfl
theorem begin_eq (s : MachineState) (pc : s.pc=4096) (ptr : s.getReg .x2=sp) :
  beginAt.toState s 4096=s:=by
 rw [← pc]
 unfold beginAt
 rw [← SymState.toState_setReg,SymState.init_toState]
 exact set_same _ _ _ (by decide) ptr
theorem run (s : MachineState) (pc : s.pc=4096) (ptr : s.getReg .x2=sp) :
   Steps keygenImage s 115 115 (prf0.res.toState s) ∧
   fetch keygenImage (prf0.res.toState s)=some (.base .ECALL):=by
 have b0:=symRunAux_sound {} keygenImage s _ _ _ _ _ enter
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b1:=symRunAux_sound {} keygenImage s _ _ _ _ _ main
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b2:=symRunAux_sound {} keygenImage s _ _ _ _ _ retain
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b3:=symRunAux_sound {} keygenImage s _ _ _ _ _ prf0
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [begin_eq s pc ptr] at b0
 exact ⟨((b0.1.trans b1.1).trans b2.1).trans b3.1,b3.2.2 rfl⟩
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
attribute [local irreducible] keygenImage
theorem load (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i < 4) :
  (s.writeBytesAsWords 0 (bytes sk)).getMem (BitVec.ofNat 64 (8*i)) =
   sk.extractLsb' (64*i) 64 := by
 have h:=getMem_of_getByte (n:=32) (s.writeBytesAsWords 0 (bytes sk)) 0 sk
  (by decide) (by decide)
  (getByte_writeBytesAsWords_bytes (n:=32) s 0 sk (by decide) (by decide)) i (by omega)
 simpa using h
theorem start_word (sk : SecretKey) (i : Nat) (hi : i < 4) :
  (start sk).getMem (BitVec.ofNat 64 (8*i)) = sk.extractLsb' (64*i) 64 := by
 simp only [start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.getMem_setReg]
 exact load _ sk i hi
theorem aligned_read (s : MachineState) (base : Word) (n : Nat) (v : Bytes (8*n))
   (al : base.toNat % 8=0) (bound : base.toNat+8*n < 2^64)
   (words : ∀ i < n,s.getMem (base + BitVec.ofNat 64 (8*i)) =
     v.extractLsb' (64*i) 64) : readBuffer s base.toNat (8*n) = v := by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [readBuffer_getLsbD s _ _ _ hi]
 have hp : i/8=8*(i/64)+(i/8)%8:=by omega
 rw [hp,getByte_aligned_eq s base al (i/64) ((i/8)%8) (by omega) (by omega),
   words (i/64) (by omega),extractByte_getLsbD,BitVec.getLsbD_extractLsb']
 have hidx : 64*(i/64) + ((i/8)%8*8+i%8)=i:=by omega
 simp only [show i%8 < 8 by omega, show (i/8)%8*8+i%8 < 64 by omega,
   decide_true,Bool.true_and,hidx]
def header (j : Nat) : Word:=BitVec.ofNat 64 (Flow.hdr 1 0 3 0 j 0 0)
def keyWord (sk : SecretKey) (j : Nat) : Nat→ Word
 | 0=>header j
 | 2 => sk.extractLsb' 128 64
 | 3 => sk.extractLsb' 192 64
 | _=>BitVec.ofNat 64 0
theorem pack (p : BitVec 128) (a : Nat) (ha : a < 2^64) :
   BitVec.ofNat 512 (a+p.toNat*2^128) =
     (p ++ (0#64 ++ BitVec.ofNat 64 a)).setWidth 512:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth]
 apply congrArg (fun n=>n % 2^512)
 rw [BitVec.toNat_append,BitVec.toNat_append]
 change a+p.toNat*2^128=p.toNat <<< 128 ||| ((0 <<< 64) ||| (a % 2^64))
 rw [Nat.zero_shiftLeft,Nat.zero_or,Nat.mod_eq_of_lt ha]
 exact (Nat.add_comm _ _).trans <| (congrArg (· + a)
   (Nat.shiftLeft_eq p.toNat 128).symm).trans
     (Nat.shiftLeft_add_eq_or_of_lt (lt_trans ha (by decide : 2^64 < 2^128)) _)
def plain (sk : SecretKey) (j : Nat) :=
 (Flow.seedOf sk ++ (0#64 ++ header j)).setWidth 512
def asQuery (v : BitVec 512) : Query:=⟨0,v⟩
theorem encoded (sk : SecretKey) (j : Nat) :
  Flow.groupKey (Flow.seedOf sk) 3 0 0 j=asQuery (plain sk j):=by
 have hh : Flow.hdr 1 0 3 0 j 0 0 < 2^64:=by unfold Flow.hdr; omega
 have h0 : Flow.hdr 1 0 3 0 j 0 0 + 0%2^64*2^64=Flow.hdr 1 0 3 0 j 0 0:=by
  simp
 exact (congrArg (fun a=>Flow.one (a + (Flow.seedOf sk).toNat*2^128)) h0).trans
  (congrArg asQuery (pack _ _ hh))
theorem key_extract (sk : SecretKey) (j k : Nat) (hk : k < 8) :
   (plain sk j).extractLsb' (64*k) 64 = keyWord sk j k := by
 unfold plain
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append]
 interval_cases k <;> simp only [keyWord,Flow.seedOf,BitVec.getLsbD_extractLsb',
   BitVec.getLsbD_append,hi,decide_true,Bool.true_and]
 all_goals first | rfl | (simp (disch:=omega) [BitVec.getLsbD_of_ge])
 · simp [hi,show i < 512 by omega,show i < 128 by omega]
 · omega
 · simp [show 128+i < 512 by omega,show i < 128 by omega]
 · simp [show 192+i < 512 by omega,show ¬192+i < 128 by omega,
     show 192+i-128 < 128 by omega]
def input : Word:=16776680
def dest (j : Nat) : Word:=BitVec.ofNat 64 (16776120 + j*32)
theorem query (s : MachineState) (sk : SecretKey) (j : Nat)
   (src : s.getReg .x10=input) (len : s.getReg .x11=64)
   (h : ∀ i < 8,s.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk j i) :
   hashInput s=Flow.groupKey (Flow.seedOf sk) 3 0 0 j:=by
 unfold hashInput
 rw [src,len,encoded]
 refine Sigma.ext rfl (heq_of_eq ?_)
 exact aligned_read s input 8 _ (by decide) (by decide)
   (fun i hi=>(h i hi).trans (key_extract sk j i hi).symm)
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def repack (x : Word) :=
 let b:=fun j=>(extractByte x j).zeroExtend 64
 (((((b 1 <<< (8 : Nat)) ||| b 0) ||| ((b 2 <<< (16 : Nat)) ||| (b 3 <<< (24 : Nat)))) |||
    (((b 4 <<< (32 : Nat)) ||| (b 5 <<< (40 : Nat))) ||| (b 6 <<< (48 : Nat)))) |||
    (b 7 <<< (56 : Nat)))
theorem repacked (x : Word) : repack x=x:=by
 let bs:=(List.range 8).map (extractByte x)
 have h : repack x=bytesToWordLE bs:=by
   dsimp only [repack,bytesToWordLE]
   rw [BitVec.or_comm ((extractByte x 1).zeroExtend 64 <<< (8 : Nat)) _]
   simp only [BitVec.or_assoc]
   rfl
 rw [h]
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 have hj : i/8 < 8:=by omega
 have hc:=A156.KeyBytes.extractByte_bytesToWordLE bs (i/8) hj
 have hx : bs[i/8]?.getD 0=extractByte x (i/8):=by
   simp [bs,hj]
 rw [hx] at hc
 have hv:=congrArg (fun y=>BitVec.getLsbD y (i%8)) hc
 simpa only [A156.KeyBytes.extractByte_getLsbD,show i%8 < 8 by omega,decide_true,
   Bool.true_and,show i/8*8+i%8=i by omega] using hv
def fstState (sk : SecretKey):=prf0.res.toState (start sk)
theorem first_words (sk : SecretKey) :
   ∀ i < 8,(fstState sk).getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk 0 i:=by
 intro i hi
 interval_cases i <;> first | rfl | skip
 · change repack ((start sk).getMem (BitVec.ofNat 64 (8*2)))=_
   rw [repacked,start_word sk 2 (by decide)]
   rfl
 · change repack ((start sk).getMem (BitVec.ofNat 64 (8*3)))=_
   rw [repacked,start_word sk 3 (by decide)]
   rfl
structure Ready (sk : SecretKey) (j : Nat) (s : MachineState) : Prop where
 ec : fetch keygenImage s=some (.base .ECALL)
 req : s.getReg .x5=0
 valid : hashArgumentsValid s=true
 input_eq : hashInput s=Flow.groupKey (Flow.seedOf sk) 3 0 0 j
theorem allowed (s : MachineState) (j : Nat) (hj : j < 5)
  (src : s.getReg .x10=input) (len : s.getReg .x11=64) (out : s.getReg .x12=dest j) :
  hashArgumentsValid s=true:=by
 unfold hashArgumentsValid
 rw [src,len,out]
 interval_cases j <;> decide +kernel
theorem first_ready (sk : SecretKey) : Ready sk 0 (fstState sk) :=
 ⟨(run _ (start_pc sk) (start_sp sk)).2, rfl, allowed _ 0 (by decide) rfl rfl rfl,
   query _ sk 0 rfl rfl (first_words sk)⟩
end A156.KeyPrefix
end
section
noncomputable section
namespace A156.HiddenSeed.Reliability
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open A156.Trace A156.Flow A156.Frozen A156.Sampling A156.Support A156.Frequency
open A156.Yukon A156.Early.Weighted A156.Early.KeyHiding A156.Early.StoppedPrefix
open A156.Early.LoggedForgery A156.Early.CoinsLift A156.Early.SecurityTransport
open scoped BigOperators ENNReal Classical
private theorem play_ask_done {α : Type} (g : Window.World) (q : Query) (f : Answer→ α) :
    (play g (Plan.ask q fun z=>Plan.done (f z))).2=f (g q):=rfl
private theorem root_forget_some (v : Matched) (pick : Pick) (h : v.2=some pick) :
  root (Frozen.forget v)=(projectTop v.1 pick).roots:=by
 rcases v with ⟨rs,opt⟩
 dsimp only at h
 subst h
 rfl
private theorem play_generate_eq (sk : Secret) (g : Window.World) :
  (play g (Frozen.generate sk)).2 =
   pkOf (g (rootKey (root (Frozen.forget (play g (Frozen.retained (seedOf sk))).2)))):=by
 unfold Frozen.generate
 rw [Paid.play_link]
 exact play_ask_done g _ pkOf
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Flow.table A156.Frozen.signer A156.Frozen.retained A156.Frozen.projectTop
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 A156.Shared.cells A156.Support.words A156.Support.allTables
 loggedGameJob
theorem shared_cells_subset_loggedDomain (seed : Key) (A : Key→ SignAdv) (Q : Nat) (k : Key)
  {q : Query} (hq : q ∈ Shared.cells Wire.pack (mkSecret seed k) verifier) :
  q ∈ loggedDomain seed A Q :=
 Support.part (n:=128) _ k (List.mem_append.mpr (.inl hq))
theorem loggedWorlds_balanced_shared (seed : Key) (z : Window.World) (A : Key→ SignAdv)
  (Q : Nat) (k : Key) :
  ∀ q ∈ Shared.cells Wire.pack (mkSecret seed k) verifier,
   Balanced (loggedWorlds seed z A Q) q :=
 fun _ hq=>Support.balanced z (shared_cells_subset_loggedDomain seed A Q k hq)
theorem supported_not_works (sk : Secret) (z : Window.World) :
   Eager.supported (Shared.cells Wire.pack sk verifier)
     (fun g => ¬ Shared.works Wire.pack sk verifier g):=by
 intro g h hagr
 have hreq : Support.restrict z (Shared.cells Wire.pack sk verifier) h =
     Support.restrict z (Shared.cells Wire.pack sk verifier) g:=by
   funext q
   unfold Support.restrict
   by_cases hq : q ∈ Shared.cells Wire.pack sk verifier
   · rw [if_pos hq,if_pos hq]
     exact hagr q hq
   · rw [if_neg hq,if_neg hq]
 have hw:=Shared.restrict_works Wire.pack sk verifier z h
 have hg:=Shared.restrict_works Wire.pack sk verifier z g
 rw [hreq] at hw
 exact not_congr (hw.symm.trans hg)
theorem loggedWorlds_not_works_le (seed : Key) (z : Window.World) (A : Key→ SignAdv)
   (Q : Nat) (k : Key) :
   let X:=loggedWorlds seed z A Q
   2 ^ 132 * mass X (fun g => ¬ Shared.works Wire.pack (mkSecret seed k) verifier g) ≤
     X.length:=by
 intro X
 let sk:=mkSecret seed k
 let S:=Shared.cells Wire.pack sk verifier
 let P : Window.World→ Prop:=fun g => ¬ Shared.works Wire.pack sk verifier g
 have hcross : (allTables z S).length * mass X P=X.length * mass (allTables z S) P :=
   Eager.cross X z S P (loggedWorlds_balanced_shared seed z A Q k) (supported_not_works sk z)
 have hstrong : 2 ^ 132 * mass (allTables z S) P ≤ (allTables z S).length :=
   Virtual.frozen_strong sk z
 have hpos : 0 < (allTables z S).length:=Support.not_empty z S
 apply Nat.le_of_mul_le_mul_left _ hpos
 calc (allTables z S).length * (2 ^ 132 * mass X P)
     = 2 ^ 132 * ((allTables z S).length * mass X P):=by
       rw [← Nat.mul_assoc,Nat.mul_comm (allTables z S).length (2 ^ 132),Nat.mul_assoc]
   _=2 ^ 132 * (X.length * mass (allTables z S) P):=by rw [hcross]
   _=X.length * (2 ^ 132 * mass (allTables z S) P):=by
       rw [← Nat.mul_assoc,Nat.mul_comm (2 ^ 132) X.length,Nat.mul_assoc]
   _ ≤ X.length * (allTables z S).length:=Nat.mul_le_mul_left X.length hstrong
   _=(allTables z S).length * X.length:=Nat.mul_comm _ _
private theorem nat_mul_wsum {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * wsum xs f=wsum xs (fun x=>c * f x):=by
  induction xs with
  | nil=>simp [wsum]
  | cons x xs ih =>
    change c * (f x + wsum xs f)=c * f x + wsum xs (fun y=>c * f y)
    rw [Nat.mul_add,ih]
private theorem wsum_le_const {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs,f x ≤ B) :
    wsum xs f ≤ xs.length * B:=by
  induction xs with
  | nil=>simp [wsum]
  | cons x xs ih =>
    change f x + wsum xs f ≤ (xs.length + 1) * B
    have hx:=h x List.mem_cons_self
    have hxs:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul,Nat.one_mul]
    omega
theorem worlds_not_works_le (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  let W:=HiddenSeed.worlds z Q A seed
  2 ^ 132 * mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) ≤
   W.length:=by
 intro W
 let X:=loggedWorlds seed z A Q
 let K:=Support.words 128
 change 2 ^ 132 * mass (prodList X K)
   (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) ≤
   (prodList X K).length
 rw [mass_prodList_swap,nat_mul_wsum,prodList_length,Nat.mul_comm X.length K.length]
 exact wsum_le_const K _ X.length (fun k _=>loggedWorlds_not_works_le seed z A Q k)
private theorem pair_eq_of_snd {α β : Type} (v : α × β) {b : β} (h : v.2=b) :
    v=(v.1,b):=by
  cases v; dsimp only at h; subst h; rfl
private theorem works_retained_some (sk : Secret) (g : Window.World)
  (hw : Shared.works Wire.pack sk verifier g) :
  ∃ pick,(play g (Frozen.retained (seedOf sk))).2.2=some pick:=by
 cases hopt : (play g (Frozen.retained (seedOf sk))).2.2 with
 | none =>
  exfalso
  obtain ⟨sig,hsig,_⟩:=hw default
  have hmiss:=Frozen.top_miss Wire.pack sk g default hopt
  have hnone : (play g (Frozen.signFull Wire.pack sk default)).2=none :=
   congrArg Prod.snd hmiss
  rw [hnone] at hsig
  cases hsig
 | some pick=>exact ⟨pick,rfl⟩
private theorem works_not_topError (sk : Secret) (g : Window.World) (pick : Pick)
  (hpick : (play g (Frozen.retained (seedOf sk))).2.2=some pick) :
  ¬ Shared.topError Wire.pack sk g:=by
 intro htop
 have hteq : (play g (table (Shared.control Wire.pack) (seedOf sk))).2.2 =
   (Frozen.forget (play g (Frozen.retained (seedOf sk))).2).2 :=
  congrArg (fun p=>p.2.2) (Frozen.table_eq (Frozen.renderWith Wire.pack default) g (seedOf sk))
 have hnone : (play g (table (Shared.control Wire.pack) (seedOf sk))).2.2=none:=htop
 rw [hteq] at hnone
 unfold Frozen.forget at hnone
 simp only [hpick,Option.map_some] at hnone
 cases hnone
private theorem works_generate_nondefault (sk : Secret) (g : Window.World) (pick : Pick)
  (hpick : (play g (Frozen.retained (seedOf sk))).2.2=some pick) :
  (play g (Frozen.generate sk)).2 =
   pkOf (g (rootKey (projectTop (play g (Frozen.retained (seedOf sk))).2.1 pick).roots)) :=
 (play_generate_eq sk g).trans
  (congrArg (fun p=>pkOf (g (rootKey p))) (root_forget_some _ pick hpick))
theorem works_eliminates_all_failures (sk : Secret) (g : Window.World)
  (hw : Shared.works Wire.pack sk verifier g) :
  (∃ pick,(play g (Frozen.retained (seedOf sk))).2.2=some pick) ∧
  ¬ Shared.topError Wire.pack sk g ∧
  (∃ rs pick,(play g (Frozen.retained (seedOf sk))).2=(rs,some pick) ∧
   (play g (Frozen.generate sk)).2=pkOf (g (rootKey (projectTop rs pick).roots))) ∧
  (∀ m,∃ sig,
   (play g (Frozen.signFull Wire.pack sk m)).2=some sig ∧
   (play g (verify verifier (play g (Frozen.generate sk)).2 m sig)).2=true):=by
 obtain ⟨pick,hpick⟩:=works_retained_some sk g hw
 exact ⟨⟨pick,hpick⟩,
  works_not_topError sk g pick hpick,
  ⟨(play g (Frozen.retained (seedOf sk))).2.1,pick,
   pair_eq_of_snd _ hpick,
   works_generate_nondefault sk g pick hpick⟩,
  hw⟩
theorem per_seed_not_works_prob_le (z : Window.World) (Q : Nat) (A : Key→ SignAdv) (seed : Key) :
  let W:=HiddenSeed.worlds z Q A seed
  (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
    (W.length : ℝ≥0∞) ≤
   (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
 intro W
 have hWpos : 0 < W.length:=HiddenSeed.positive z Q A seed
 have hWne : (W.length : ℝ≥0∞) ≠ 0:=Nat.cast_ne_zero.mpr hWpos.ne'
 have hWfin : (W.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
 have h2ne : (2 ^ 132 : ℝ≥0∞) ≠ 0:=by positivity
 have h2fin : (2 ^ 132 : ℝ≥0∞) ≠ ⊤ := by finiteness
 rw [ENNReal.div_le_iff hWne hWfin,one_div,mul_comm,
   ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl h2ne) (Or.inl h2fin),mul_comm]
 have hnat:=worlds_not_works_le z Q A seed
 have hcast : ((2 ^ 132 * mass W (fun gk =>
   ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : Nat) : ℝ≥0∞) ≤
   (W.length : ℝ≥0∞):=Nat.cast_le.mpr hnat
 simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hcast
def goodWin (z : Window.World) (Q : Nat) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
  let W:=HiddenSeed.worlds z Q A seed
  (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
    Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
   (W.length : ℝ≥0∞)
theorem win_le_goodWin_add (z : Window.World) (Q : Nat) (A : Key→ SignAdv) :
   HiddenSeed.win z Q A ≤ goodWin z Q A + (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
 unfold HiddenSeed.win goodWin
 have hseed : ∀ seed : Key,
     let W:=HiddenSeed.worlds z Q A seed
     (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞) ≤
       (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
         (W.length : ℝ≥0∞) + (1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞):=by
   intro seed W
   have hsplit : mass W (LoggedWinInBudget seed A Q) ≤
       mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) +
       mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1):=by
     have hu:=A156.Counts.union (xs:=W)
       (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1)
       (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1)
     refine Nat.le_trans ?_ hu
     apply List.countP_mono_left
     intro gk _ hwin
     simp only [decide_eq_true_eq] at hwin ⊢
     by_cases hw : Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1
     · exact .inl ⟨hwin,hw⟩
     · exact .inr hw
   have hcast : (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) ≤
       (mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
         Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) +
       (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞):=by
     simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ≥0∞)).mpr hsplit
   calc (mass W (LoggedWinInBudget seed A Q) : ℝ≥0∞) / (W.length : ℝ≥0∞)
       ≤ ((mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) +
         (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞)) /
         (W.length : ℝ≥0∞):=ENNReal.div_le_div_right hcast _
     _=(mass W (fun gk=>LoggedWinInBudget seed A Q gk ∧
           Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) / (W.length : ℝ≥0∞) +
         (mass W (fun gk => ¬ Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
           (W.length : ℝ≥0∞):=ENNReal.add_div
     _ ≤ _:=add_le_add (le_refl _) (per_seed_not_works_prob_le z Q A seed)
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ : Finset Key)) (fun seed _=>hseed seed)
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at hsum
 have hcard : Fintype.card Key=2 ^ 128:=by simp [Key]
 rw [hcard,nsmul_eq_mul] at hsum
 calc (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ∑ seed : Key,
       (mass (HiddenSeed.worlds z Q A seed) (LoggedWinInBudget seed A Q) : ℝ≥0∞) /
         ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)
     ≤ (((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ *
       ((∑ seed : Key,
           (mass (HiddenSeed.worlds z Q A seed) (fun gk=>LoggedWinInBudget seed A Q gk ∧
               Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
             ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)) +
         ((2 ^ 128 : Nat) : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞))) :=
       mul_le_mul_of_nonneg_left hsum zero_le
   _=(((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ *
         (∑ seed : Key,
           (mass (HiddenSeed.worlds z Q A seed) (fun gk=>LoggedWinInBudget seed A Q gk ∧
               Shared.works Wire.pack (mkSecret seed gk.2) verifier gk.1) : ℝ≥0∞) /
             ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞)) +
       ((((2 ^ 128 : Nat) : ℝ≥0∞))⁻¹ * ((2 ^ 128 : Nat) : ℝ≥0∞)) *
         ((1 : ℝ≥0∞) / (2 ^ 132 : ℝ≥0∞)):=by rw [mul_add,mul_assoc]
   _=_:=by
       have hnz : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ 0:=by positivity
       have hfin : ((2 ^ 128 : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
       rw [ENNReal.inv_mul_cancel hnz hfin,one_mul]
end A156.HiddenSeed.Reliability
end
end
section
set_option Elab.async false
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def Protected (x : Word):=x.toNat < 16776120∨16776688 ≤ x.toNat
def Keeps (s t : MachineState) := ∀ x,Protected x→ t.getMem x=s.getMem x
theorem Keeps.trans {s t u : MachineState} (a : Keeps s t) (b : Keeps t u) :
    Keeps s u:=fun x hx=>(b x hx).trans (a x hx)
theorem Protected.notHeader {x : Word} (hx : Protected x) : x ≠ input:=by
  intro eq
  subst x
  exact (by decide : ¬ ((16776680 : Nat) < 16776120∨16776688 ≤ 16776680)) hx
theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
   (h : ∀ i < ws.length,a ≠ base + BitVec.ofNat 64 (8 * i)) :
   (s.writeWords base ws).getMem a=s.getMem a:=by
 induction ws generalizing s base with
 | nil=>rfl
 | cons w ws ih =>
   simp only [MachineState.writeWords]
   rw [ih]
   · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
   · intro i hi
     have hne:=h (i + 1) (by simp; omega)
     intro heq; apply hne
     rw [heq,BitVec.add_assoc]; congr 1
     apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
     have h8 : (8 : Word).toNat=8:=rfl; rw [h8]; omega
theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
   (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
   (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
   (writeHash s ans).getMem a=s.getMem a:=by
 unfold writeHash; rw [MachineState.getMem_setPC]
 apply getMem_writeWords_ne; intro i hi
 simp only [List.length_cons,List.length_nil] at hi
 rcases (show i=0∨i=1∨i=2∨i=3 by omega) with rfl | rfl | rfl | rfl
 · simpa using h0
 · exact h1
 · exact h2
 · exact h3
theorem Keeps.write (s : MachineState) (a : BitVec 256) (j : Nat) (hj : j < 5)
  (dst : s.getReg .x12=dest j) : Keeps s (writeHash s a):=by
 intro x hx
 apply writeHash_getMem_ne
 all_goals rw [dst]; intro eq; subst x; apply absurd hx; unfold Protected
 all_goals interval_cases j <;> decide +kernel
theorem payload_safe (i : Nat) (hi : i < 8) (nz : i ≠ 0) :
  Protected (input + BitVec.ofNat 64 (8*i)):=by
 right
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,show input.toNat=16776680 from rfl]
 omega
theorem high_bits (seed : BitVec 128) (x y : Word) (i : Nat) (nz : i ≠ 0) :
  ((seed ++ (0#64 ++ x)).setWidth 512).extractLsb' (64*i) 64 =
   ((seed ++ (0#64 ++ y)).setWidth 512).extractLsb' (64*i) 64 := by
 apply BitVec.eq_of_getLsbD_eq
 intro k hk
 simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append,
  if_neg (show ¬ (64*i+k < 64) by omega)]
theorem key_tail (sk : SecretKey) (j i : Nat) (hi : i < 8) (nz : i ≠ 0) :
  keyWord sk 0 i=keyWord sk j i :=
 (key_extract sk 0 i hi).symm.trans ((high_bits (Flow.seedOf sk)
  (header 0) (header j) i nz).trans (key_extract sk j i hi))
theorem saved {v s : MachineState} (sk : SecretKey) (j : Nat)
    (before : ∀ i < 8,v.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk 0 i)
    (old : Keeps v s) (hd : s.getMem input=header j) :
    ∀ i < 8,s.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk j i:=by
  intro i hi
  by_cases h : i=0
  · subst i
    rw [show input + BitVec.ofNat 64 (8*0)=input by decide +kernel]
    exact hd
  · exact (old _ (payload_safe i hi h)).trans ((before i hi).trans (key_tail sk j i hi h))
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def request (sk : SecretKey) (j : Nat):=Flow.groupKey (Flow.seedOf sk) 3 0 0 j
theorem cont_eq (s : MachineState) (pc : Word) (hp : s.pc=pc)
  (sptr : s.getReg .x2=16775760) (g : s.getReg .x13=0) :
  cont.toState s pc=s:=by
 subst pc
 unfold cont prep
 rw [← SymState.toState_setReg,← SymState.toState_setReg,SymState.init_toState,
  set_same _ _ _ (by decide) (show s.getReg .x2=(E.c 16775760).eval s from sptr)]
 exact set_same _ _ _ (by decide) g
def st0 (sk : SecretKey):=fstState sk
def done0 (h : Hash) (sk : SecretKey):=writeHash (st0 sk) (h (request sk 0))
theorem keep0 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done0 h sk) :=
 Keeps.write _ _ 0 (by decide) rfl
def st1 (h : Hash) (sk : SecretKey):=prf1.res.toState (done0 h sk)
def done1 (h : Hash) (sk : SecretKey):=writeHash (st1 h sk) (h (request sk 1))
theorem spill1 (s : MachineState) :
  (prf0.res.toState s).getMem 16775808=header 1:=by
 have w : (prf0.res.toState s).getMem 16775808=268447745:=by rfl
 exact w.trans (by decide +kernel)
theorem frame1 (s : MachineState) : Keeps s (prf1.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775808) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head1 (s : MachineState) :
  (prf1.res.toState s).getMem input=s.getMem 16775808:=by
 change (0#64 ||| s.getMem 16775808)=_
 rw [BitVec.zero_or]
theorem keep1 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done1 h sk) :=
 ((keep0 h sk).trans (frame1 _)).trans (Keeps.write _ _ 1 (by decide) rfl)
theorem ready1 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done0 h sk) 7 7 (st1 h sk)∧Ready sk 1 (st1 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done0 h sk) _ _ _ _ _ prf1
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done0 h sk); simp)
 rw [cont_eq (done0 h sk) 4564 rfl rfl rfl] at b
 have hold:=keep0 h sk
 have header_ok:=(head1 (done0 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill1 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 1 (by decide) rfl rfl rfl,
   query _ sk 1 rfl rfl (saved sk 1 (first_words sk) (hold.trans (frame1 _)) header_ok)⟩
def st2 (h : Hash) (sk : SecretKey):=prf2.res.toState (done1 h sk)
def done2 (h : Hash) (sk : SecretKey):=writeHash (st2 h sk) (h (request sk 2))
theorem spill2 (s : MachineState) :
  (prf0.res.toState s).getMem 16775800=header 2:=by
 have w : (prf0.res.toState s).getMem 16775800=536883201:=by rfl
 exact w.trans (by decide +kernel)
theorem frame2 (s : MachineState) : Keeps s (prf2.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775800) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head2 (s : MachineState) :
  (prf2.res.toState s).getMem input=s.getMem 16775800:=by
 change (0#64 ||| s.getMem 16775800)=_
 rw [BitVec.zero_or]
theorem keep2 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done2 h sk) :=
 ((keep1 h sk).trans (frame2 _)).trans (Keeps.write _ _ 2 (by decide) rfl)
theorem ready2 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done1 h sk) 7 7 (st2 h sk)∧Ready sk 2 (st2 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done1 h sk) _ _ _ _ _ prf2
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done1 h sk); simp)
 rw [cont_eq (done1 h sk) 4596 rfl rfl rfl] at b
 have hold:=keep1 h sk
 have header_ok:=(head2 (done1 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill2 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 2 (by decide) rfl rfl rfl,
   query _ sk 2 rfl rfl (saved sk 2 (first_words sk) (hold.trans (frame2 _)) header_ok)⟩
def st3 (h : Hash) (sk : SecretKey):=prf3.res.toState (done2 h sk)
def done3 (h : Hash) (sk : SecretKey):=writeHash (st3 h sk) (h (request sk 3))
theorem spill3 (s : MachineState) :
  (prf0.res.toState s).getMem 16775792=header 3:=by
 have w : (prf0.res.toState s).getMem 16775792=805318657:=by rfl
 exact w.trans (by decide +kernel)
theorem frame3 (s : MachineState) : Keeps s (prf3.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775792) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head3 (s : MachineState) :
  (prf3.res.toState s).getMem input=s.getMem 16775792:=by
 change (0#64 ||| s.getMem 16775792)=_
 rw [BitVec.zero_or]
theorem keep3 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done3 h sk) :=
 ((keep2 h sk).trans (frame3 _)).trans (Keeps.write _ _ 3 (by decide) rfl)
theorem ready3 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done2 h sk) 7 7 (st3 h sk)∧Ready sk 3 (st3 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done2 h sk) _ _ _ _ _ prf3
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done2 h sk); simp)
 rw [cont_eq (done2 h sk) 4628 rfl rfl rfl] at b
 have hold:=keep2 h sk
 have header_ok:=(head3 (done2 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill3 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 3 (by decide) rfl rfl rfl,
   query _ sk 3 rfl rfl (saved sk 3 (first_words sk) (hold.trans (frame3 _)) header_ok)⟩
def st4 (h : Hash) (sk : SecretKey):=prf4.res.toState (done3 h sk)
def done4 (h : Hash) (sk : SecretKey):=writeHash (st4 h sk) (h (request sk 4))
theorem spill4 (s : MachineState) :
  (prf0.res.toState s).getMem 16775784=header 4:=by
 have w : (prf0.res.toState s).getMem 16775784=1073754113:=by rfl
 exact w.trans (by decide +kernel)
theorem frame4 (s : MachineState) : Keeps s (prf4.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775784) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head4 (s : MachineState) :
  (prf4.res.toState s).getMem input=s.getMem 16775784:=by
 change (0#64 ||| s.getMem 16775784)=_
 rw [BitVec.zero_or]
theorem keep4 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done4 h sk) :=
 ((keep3 h sk).trans (frame4 _)).trans (Keeps.write _ _ 4 (by decide) rfl)
theorem ready4 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done3 h sk) 7 7 (st4 h sk)∧Ready sk 4 (st4 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done3 h sk) _ _ _ _ _ prf4
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done3 h sk); simp)
 rw [cont_eq (done3 h sk) 4660 rfl rfl rfl] at b
 have hold:=keep3 h sk
 have header_ok:=(head4 (done3 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill4 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 4 (by decide) rfl rfl rfl,
   query _ sk 4 rfl rfl (saved sk 4 (first_words sk) (hold.trans (frame4 _)) header_ok)⟩
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Paid A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute
theorem tick {s t : MachineState} {sk : SecretKey} {j n : Nat}
    (h : Hash) (fuel : Nat) (l : Log) (c b : Nat)
    (steps : Steps keygenImage s n n t) (ready : Ready sk j t) :
    observe h (Riscv.execute keygenImage (fuel+1+n) s) l c b =
      observe h (Riscv.execute keygenImage fuel (writeHash t (h (request sk j))))
        ((request sk j,h (request sk j))::l) (c+n+130) (b+1):=by
  rw [steps.execute,map_eq_bind_pure_comp,Function.comp_def,observe_next,
    execute_hash _ ready.ec ready.req ready.valid,ready.input_eq]
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact observe_hash h l (c+n) b (request sk j)
    (fun a=>Riscv.execute keygenImage fuel (writeHash t a))
def queries (h : Hash) (sk : SecretKey) : Log :=
 [(request sk 0,h (request sk 0)),(request sk 1,h (request sk 1)),
  (request sk 2,h (request sk 2)),(request sk 3,h (request sk 3)),
  (request sk 4,h (request sk 4))]
theorem prefix_run (h : Hash) (sk : SecretKey) (fuel : Nat) :
  observe h (Riscv.execute keygenImage (fuel+148) (start sk)) [] 0 0 =
  observe h (Riscv.execute keygenImage fuel (done4 h sk)) (queries h sk).reverse 793 5:=by
 have t0:=tick h (fuel+32) [] 0 0 (run _ (start_pc sk) (start_sp sk)).1 (first_ready sk)
 have t1:=tick h (fuel+24) [(request sk 0,h (request sk 0))] 245 1
  (ready1 h sk).1 (ready1 h sk).2
 have t2:=tick h (fuel+16) [(request sk 1,h (request sk 1)),(request sk 0,h (request sk 0))]
  382 2 (ready2 h sk).1 (ready2 h sk).2
 have t3:=tick h (fuel+8) [(request sk 2,h (request sk 2)),(request sk 1,h (request sk 1)),
  (request sk 0,h (request sk 0))] 519 3 (ready3 h sk).1 (ready3 h sk).2
 have t4:=tick h fuel [(request sk 3,h (request sk 3)),(request sk 2,h (request sk 2)),
  (request sk 1,h (request sk 1)),(request sk 0,h (request sk 0))] 656 4
  (ready4 h sk).1 (ready4 h sk).2
 exact (((t0.trans t1).trans t2).trans t3).trans t4
end A156.KeyPrefix
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_high : Valid high:=by constructor <;> decide +kernel
theorem scan_high : (plan high).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_suffix : Valid suffix:=by constructor <;> decide +kernel
theorem scan_suffix : (plan suffix).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_nodes : Valid nodes:=by constructor <;> decide +kernel
theorem scan_nodes : (plan nodes).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_path : Valid path:=by constructor <;> decide +kernel
theorem scan_path : (plan path).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag
| before | zero | setup | upper | word | init | limit
| head | shift | mask | ptr | read | dec | rest | inner
| tail | inc | sub | outer | after
deriving DecidableEq,Repr
def mark (x : Word) : Tag :=
 let n:=x.toNat
 if n < 0x356c then
  if n=0x1000∨n=0x1004∨(0x1010 ≤ n∧n ≤ 0x1060)∨0x34fc ≤ n
   then .before else .after
 else if n > 0x366c then .after
 else if n=0x356c then .zero
 else if n < 0x357c then .setup
 else if n=0x357c then .upper
 else if n=0x3580 then .word
 else if n < 0x35c4 then .init
 else if n=0x35c4 then .limit
 else if n=0x35c8 then .head
 else if n=0x35cc then .shift
 else if n=0x35d0 then .mask
 else if n=0x35d4 then .ptr
 else if n < 0x35f4 then .read
 else if n=0x35f4 then .dec
 else if n=0x35f8 then .rest
 else if n=0x35fc then .inner
 else if n < 0x3664 then .tail
 else if n=0x3664 then .inc
 else if n=0x3668 then .sub
 else .outer
def rule : Tag→ Rule Tag
| .before => .pass [] [.before,.zero,.after]
| .zero => .alu .x12 .add (.reg .x0) (.imm 0) .setup
| .setup => .pass [.x12] [.setup,.upper]
| .upper => .alu .x17 .add (.imm 0x3000) (.imm 0) .word
| .word => .alu .x17 (.w .add) (.reg .x17) (.imm (-0x6e9)) .init
| .init => .pass [.x12,.x17] [.init,.limit]
| .limit => .alu .x18 .add (.reg .x0) (.imm 42) .head
| .head => .pass [.x12,.x17,.x18] [.shift]
| .shift => .alu .x20 .srl (.reg .x17) (.imm 6) .mask
| .mask => .alu .x20 .and (.reg .x20) (.imm (-4)) .ptr
| .ptr => .alu .x20 .add (.reg .x16) (.reg .x20) .read
| .read => .pass [.x12,.x17,.x18,.x16,.x20] [.read,.dec]
| .dec => .alu .x20 .add (.reg .x20) (.imm (-4)) .rest
| .rest => .pass [.x12,.x17,.x18,.x16,.x20] [.inner]
| .inner => .branch .ne .x20 .x16 .read .tail
| .tail => .pass [.x12,.x17,.x18] [.tail,.inc]
| .inc => .alu .x12 .add (.reg .x12) (.imm 1) .sub
| .sub => .alu .x17 .add (.reg .x17) (.imm (-233)) .outer
| .outer => .branch .ne .x12 .x18 .head .after
| .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def index (n : Nat):=BitVec.ofNat 64 (42-n)
def width (n : Nat):=(733+233*n)/256
def maskValue (n : Nat):=BitVec.ofNat 64 (733+233*n)
def distance (j : Nat):=BitVec.ofNat 64 (4*j)
def total : Nat→ Nat
 | 0=>0
 | n+1=>total n + width (n+1)
def site (outer : Bool) : Tag:=if outer then .outer else .inner
def bill (outer : Bool) (n j : Nat) : Nat:=if outer then n+1 else total n + j
def initial (outer : Bool):=bill outer 41 (width 42)
theorem bill_inner (o : Bool) (n j : Nat) :
  hit (site o) .inner + bill o n j=bill o n (j+1):=by
 cases o <;> simp [hit,site,bill]; omega
theorem bill_outer (o : Bool) (n : Nat) :
  hit (site o) .outer + bill o n (width (n+1))=bill o (n+1) 0:=by
 cases o <;> simp [hit,site,bill,total]; omega
theorem bill_end (o : Bool) : hit (site o) .outer + 0=bill o 0 0:=by
 cases o <;> decide
theorem computed :
  initial false=921∧initial true=42 ∧
  ∀ n : Fin 42,
   (maskValue (n.val+1) >>> 6) &&& (-4 : Word)=distance (width (n.val+1)) ∧
   0 < width (n.val+1)∧width (n.val+1) ≤ 41 ∧
   index (n.val+1) + 1=index n.val ∧
   maskValue (n.val+1) + (-233)=maskValue n.val ∧
   (index n.val != (42 : Word))=decide (n.val ≠ 0) ∧
   distance (n.val+1) + (-4)=distance n.val ∧
   distance (n.val+1) ≠ 0:=by decide +kernel
theorem shift_amount {n : Nat} (h : n < 42) :
    BinOp.and.eval (BinOp.srl.eval (maskValue (n+1)) 6) (-4)=distance (width (n+1)) :=
  (computed.2.2 ⟨n,h⟩).1
theorem inner_size {n : Nat} (h : n < 42) :
    ∃ j,j < 42∧width (n+1)=j+1:=by
  obtain ⟨_,a,b,_⟩:=computed.2.2 ⟨n,h⟩
  change 0 < width (n+1) at a
  change width (n+1) ≤ 41 at b
  exact ⟨width (n+1)-1,by omega,by omega⟩
theorem next_index {n : Nat} (h : n < 42) : index (n+1)+1=index n :=
  (computed.2.2 ⟨n,h⟩).2.2.2.1
theorem next_mask {n : Nat} (h : n < 42) : maskValue (n+1)+(-233)=maskValue n :=
  (computed.2.2 ⟨n,h⟩).2.2.2.2.1
theorem branch_outer {n : Nat} (h : n < 42) :
    CmpOp.ne.eval (index n) 42=decide (n ≠ 0):=(computed.2.2 ⟨n,h⟩).2.2.2.2.2.1
theorem next_ptr {j : Nat} (h : j < 42) (p : Word) :
    p + distance (j+1) + (-4)=p + distance j:=by
  rw [BitVec.add_assoc,show distance (j+1)+(-4)=distance j
    from (computed.2.2 ⟨j,h⟩).2.2.2.2.2.2.1]
theorem branch_inner (p : Word) (j : Nat) (h : j < 42) :
  CmpOp.ne.eval (p + distance j) p=decide (j ≠ 0):=by
 cases j with
 | zero=>simp [CmpOp.eval,distance]
 | succ n =>
  have nz : distance (n+1) ≠ 0:=(computed.2.2 ⟨n,by omega⟩).2.2.2.2.2.2.2
  simp [CmpOp.eval]; exact nz
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def Row (s : MachineState) (n : Nat) : Prop :=
 s.getReg .x12=index (n+1)∧s.getReg .x17=maskValue (n+1)∧s.getReg .x18=42
def Ptr (s : MachineState) (j : Nat) : Prop :=
 s.getReg .x20=s.getReg .x16 + distance j
def Inv (o : Bool) (q : Tag) (s : MachineState) (k : Nat) : Prop :=
 match q with
 | .before | .zero=>k=initial o
 | .setup | .upper=>k=initial o∧s.getReg .x12=0
 | .word=>k=initial o∧s.getReg .x12=0∧s.getReg .x17=0x3000
 | .init | .limit=>k=initial o∧s.getReg .x12=0∧s.getReg .x17=maskValue 42
 | .head | .shift => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1))
 | .mask => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1)) ∧
   s.getReg .x20=BinOp.srl.eval (maskValue (n+1)) 6
 | .ptr => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1)) ∧
   s.getReg .x20=distance (width (n+1))
 | .read | .dec => ∃ n j,n < 42∧j < 42∧Row s n∧Ptr s (j+1)∧k=bill o n (j+1)
 | .rest | .inner => ∃ n j,n < 42∧j < 42∧Row s n∧Ptr s j∧k=bill o n (j+1)
 | .tail | .inc => ∃ n,n < 42∧Row s n∧k=bill o n 0
 | .sub => ∃ n,n < 42∧s.getReg .x12=index n∧s.getReg .x17=maskValue (n+1) ∧
   s.getReg .x18=42∧k=bill o n 0
 | .outer => ∃ n,n < 42∧s.getReg .x12=index n∧s.getReg .x17=maskValue n ∧
   s.getReg .x18=42∧k=bill o n 0
 | .after=>k=0
variable {o : Bool} {q : Tag} {s t : MachineState} {k n j : Nat}
theorem paid (h : Inv o q s k) : hit (site o) q ≤ k:=by
 by_cases hi : q = .inner
 · subst q
   obtain ⟨n,j,_,_,_,_,rfl⟩:=h
   rw [← bill_inner]
   exact Nat.le_add_right _ _
 by_cases ho : q = .outer
 · subst q
   obtain ⟨n,_,_,_,_,rfl⟩:=h
   cases n with
   | zero=>rw [← bill_end]; exact Nat.le_add_right _ _
   | succ m=>rw [← bill_outer]; exact Nat.le_add_right _ _
 cases o <;> simp [site,hit,hi,ho]
theorem Row.frame (h : Row s n) (a : t.getReg .x12=s.getReg .x12)
  (b : t.getReg .x17=s.getReg .x17) (c : t.getReg .x18=s.getReg .x18) : Row t n :=
 ⟨a.trans h.1,b.trans h.2.1,c.trans h.2.2⟩
theorem Ptr.frame (h : Ptr s j) (a : t.getReg .x16=s.getReg .x16)
  (b : t.getReg .x20=s.getReg .x20) : Ptr t j:=by
 unfold Ptr
 rw [a,b]
 exact h
@[simp] theorem free_before (b : Bool) : hit (site b) .before=0:=by cases b <;> decide
@[simp] theorem free_zero (b : Bool) : hit (site b) .zero=0:=by cases b <;> decide
@[simp] theorem free_setup (b : Bool) : hit (site b) .setup=0:=by cases b <;> decide
@[simp] theorem free_upper (b : Bool) : hit (site b) .upper=0:=by cases b <;> decide
@[simp] theorem free_word (b : Bool) : hit (site b) .word=0:=by cases b <;> decide
@[simp] theorem free_init (b : Bool) : hit (site b) .init=0:=by cases b <;> decide
@[simp] theorem free_limit (b : Bool) : hit (site b) .limit=0:=by cases b <;> decide
@[simp] theorem free_head (b : Bool) : hit (site b) .head=0:=by cases b <;> decide
@[simp] theorem free_shift (b : Bool) : hit (site b) .shift=0:=by cases b <;> decide
@[simp] theorem free_mask (b : Bool) : hit (site b) .mask=0:=by cases b <;> decide
@[simp] theorem free_ptr (b : Bool) : hit (site b) .ptr=0:=by cases b <;> decide
@[simp] theorem free_read (b : Bool) : hit (site b) .read=0:=by cases b <;> decide
@[simp] theorem free_dec (b : Bool) : hit (site b) .dec=0:=by cases b <;> decide
@[simp] theorem free_rest (b : Bool) : hit (site b) .rest=0:=by cases b <;> decide
@[simp] theorem free_tail (b : Bool) : hit (site b) .tail=0:=by cases b <;> decide
@[simp] theorem free_inc (b : Bool) : hit (site b) .inc=0:=by cases b <;> decide
@[simp] theorem free_sub (b : Bool) : hit (site b) .sub=0:=by cases b <;> decide
@[simp] theorem free_after (b : Bool) : hit (site b) .after=0:=by cases b <;> decide
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {o : Bool} {q r : Tag} {s t : MachineState} {k : Nat}
theorem step (h : Inv o q s k) (act : (plan.rule q).holds s t r) :
   ∃ k', Inv o r t k' ∧ hit (site o) q + k' ≤ k := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp⟩
   · exact ⟨k,h,by simp⟩
   exact ⟨0,rfl,by simp⟩
 case zero =>
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨h,?_⟩,by simp⟩
   rw [up]
   rfl
 case setup =>
   obtain ⟨hk,ha⟩:=h
   obtain ⟨whereTo,up⟩:=act
   rcases whereTo with rfl|rfl <;> exact ⟨k,⟨hk,(up _ rfl).trans ha⟩,by simp⟩
 case upper =>
   obtain ⟨hk,ha⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨hk,?_,?_⟩,by simp⟩
   · simpa only [up,if_neg (by decide : Reg.x17 ≠ Reg.x12)] using ha
   rw [up]
   rfl
 case word =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨hk,?_,?_⟩,by simp⟩
   · simpa only [up,if_neg (by decide : Reg.x17 ≠ Reg.x12)] using ha
   rw [up,if_pos rfl,Src.eval,hv]
   change (BinOp.w .add).eval 12288 (-1769)=maskValue 42
   decide +kernel
 case init =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨dest,up⟩:=act
   rcases dest with rfl|rfl <;>
     exact ⟨k,⟨hk,(up _ (.inl rfl)).trans ha,(up _ (.inr rfl)).trans hv⟩,by simp⟩
 case limit =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨41,by decide,⟨?_,?_,?_⟩,hk⟩,by simp⟩
   · rw [up,if_neg (by decide : Reg.x18 ≠ Reg.x12)]; exact ha
   · rw [up,if_neg (by decide : Reg.x18 ≠ Reg.x17)]; exact hv
   rw [up]
   rfl
 case head =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨n,hn,row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp)),hk⟩,by simp⟩
 case shift =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,row.frame ?_ ?_ ?_,hk,?_⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   rw [up,if_pos rfl,Src.eval,row.2.1]
   rfl
 case mask =>
   obtain ⟨n,hn,row,hk,hd⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,row.frame ?_ ?_ ?_,hk,?_⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   rw [up,if_pos rfl,Src.eval,hd]
   exact shift_amount hn
 case ptr =>
   obtain ⟨n,hn,row,hk,hd⟩:=h
   obtain ⟨rfl,up⟩:=act
   obtain ⟨j,hj,hw⟩:=inner_size hn
   rw [hw] at hk hd
   refine ⟨k,⟨n,j,hn,hj,row.frame ?_ ?_ ?_,?_,hk⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   simp [Ptr,up,Src.eval,BinOp.eval,hd]
 case read =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp))
   have pt' : Ptr t (j+1) := pt.frame (up _ (by simp)) (up _ (by simp))
   rcases dst with rfl|rfl <;> exact ⟨k,⟨n,j,hn,hj,row',pt',hk⟩,by simp⟩
 case dec =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,j,hn,hj,row.frame ?_ ?_ ?_,?_,hk⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   unfold Ptr at pt ⊢
   rw [up,if_pos rfl,Src.eval,pt,up,if_neg (by decide : Reg.x20 ≠ Reg.x16)]
   exact next_ptr hj _
 case rest =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨n,j,hn,hj,row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp)),
     pt.frame (up _ (by simp)) (up _ (by simp)),hk⟩,by simp⟩
 case inner =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _) (up _) (up _)
   have pt' : Ptr t j := pt.frame (up _) (up _)
   refine ⟨bill o n j,?_,(bill_inner o n j).trans_le hk.ge⟩
   unfold Ptr at pt
   rw [pt,branch_inner _ _ hj] at dst
   cases j with
   | zero =>
     change r = .tail at dst
     subst r
     exact ⟨n,hn,row',rfl⟩
   | succ j =>
     change r = .read at dst
     subst r
     exact ⟨n,j,hn,by omega,row',pt',rfl⟩
 case tail =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp))
   rcases dst with rfl|rfl <;> exact ⟨k,⟨n,hn,row',hk⟩,by simp⟩
 case inc =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,?_,?_,?_,hk⟩,by simp⟩
   · rw [up,if_pos rfl,Src.eval,row.1]; exact next_index hn
   · simpa [up] using row.2.1
   simpa [up] using row.2.2
 case sub =>
   obtain ⟨n,hn,hi,hm,ht,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,?_,?_,?_,hk⟩,by simp⟩
   · simpa [up] using hi
   · rw [up,if_pos rfl,Src.eval,hm]; exact next_mask hn
   simpa [up] using ht
 case outer =>
   obtain ⟨n,hn,hi,hm,ht,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rw [hi,ht,branch_outer hn] at dst
   cases n with
   | zero =>
     change r = .after at dst
     subst r
     exact ⟨0,rfl,(bill_end o).trans_le hk.ge⟩
   | succ n =>
     change r = .head at dst
     subst r
     exact ⟨bill o n (width (n+1)),⟨n,by omega,⟨(up _).trans hi,(up _).trans hm,
       (up _).trans ht⟩,rfl⟩,(bill_outer o n).trans_le hk.ge⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp⟩
def rank (o : Bool) : Rank plan (site o):=⟨Inv o,paid,step⟩
theorem bounds {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    (seen h im fuel s).count 0x35fc ≤ 921∧(seen h im fuel s).count 0x366c ≤ 42:=by
  have hr : Ready s:=by intro e; rw [entry] at e; contradiction
  have begin' (o) : (rank o).inv (plan.mark s.pc) s (initial o) := by rw [entry]; rfl
  exact ⟨(plan.bound code checked 0x35fc rfl (rank false) h fuel s hr _ (begin' false)).trans
    computed.1.le,
    (plan.bound code checked 0x366c rfl (rank true) h fuel s hr _ (begin' true)).trans
    computed.2.1.le⟩
end A156.Clock.Division
end
section
namespace A156.Clock.Decode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open Cursor
theorem all_six {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    let pcs:=seen h im fuel s
    pcs.count 0x3564 ≤ 40∧pcs.count 0x35fc ≤ 921∧pcs.count 0x366c ≤ 42 ∧
    pcs.count 0x3814 ≤ 36∧pcs.count 0x38a4 ≤ 132∧pcs.count 0x3958 ≤ 64:=by
  have pair:=Division.bounds code h fuel s entry
  exact ⟨bounds valid_high scan_high rfl rfl code h fuel s entry,
    pair.1,pair.2,bounds valid_suffix scan_suffix rfl rfl code h fuel s entry,
    bounds valid_nodes scan_nodes rfl rfl code h fuel s entry,
    bounds valid_path scan_path rfl rfl code h fuel s entry⟩
end A156.Clock.Decode
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp A156.Images
def remaining:=rows.take 16
theorem complete {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096)
    (partialCaps : Bounded remaining (seen h im fuel s)) :
    Bounded rows (seen h im fuel s):=by
  obtain ⟨a,b,c,d,e,f⟩:=Clock.Decode.all_six code h fuel s entry
  have splitRows : rows=remaining ++ rows.drop 16:=(List.take_append_drop 16 rows).symm
  intro i hi
  rw [splitRows,List.mem_append] at hi
  rcases hi with hi|hi
  · exact partialCaps i hi
  change i ∈ [⟨13668,9,40⟩,⟨13820,16,921⟩,⟨13932,69,42⟩,⟨14356,5,36⟩,
    ⟨14500,43,132⟩,⟨14680,12,64⟩] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
theorem verification16 (sub : Submission)
  (code : (sub.image .verify).code=verifyImage.code)
  (caps : ∀ h x,Bounded remaining (visits sub h x))
  (blocks : ∀ h x,(evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2253) :
  sub.VerificationCycles 531484:=by
 refine verification sub code ?_ blocks
 intro h x
 exact complete code h CYCLE_LIMIT _ (entry_pc sub x) (caps h x)
end A156.DirectMeter
end

