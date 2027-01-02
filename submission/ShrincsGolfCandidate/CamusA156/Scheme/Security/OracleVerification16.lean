-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SecurityTransport
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SignBasics
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopMgfFreshFail
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Keygen
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.Division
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
 invoice hit (keyBlocks sk h) (signBlocks sk m h) (if hit then 2246 else 0)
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
      (play h (v (play h g).2 sig)).2=true∧blocks (play h (v (play h g).2 sig)).1=2246) :
    evalWithAnswerFn h (charged g s v) =
      invoice (play h s).2.isSome (blocks (play h g).1) (blocks (play h s).1)
        (if (play h s).2.isSome then 2246 else 0):=by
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
