import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.F5_2871.Completeness
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.Logical.Count
import Mathlib.Analysis.Complex.ExponentialBounds

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.OracleLaw
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871.Completeness
open ShrincsGolfCandidate.F5_2871.Spec (AllQueriesBounded)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two probability obligations for S2833. Every search, including one which
returns no signature, is charged by signUpper. -/
def FailureLaw : Prop := ∀sk : SecretKey,
    Pr[fun t => ∃m : Message, sign (extend ∅ t) sk m = none | drawTable] ≤ FAILURE

noncomputable def value (k : Nat) : ENNReal := (2:ENNReal)^((16:ℝ)*k/3744996)
def MomentLaw : Prop := ∀(sk : SecretKey) (m : Message),
    expectedValue drawTable (fun t=>value (signUpper (extend ∅ t) sk m)) ≤ (2:ENNReal)^16

theorem completeness_of_law (s : Submission) (law : FailureLaw)
    (bounded : ∀sk,AllQueriesBounded (s.everyMessageSucceeds sk))
    (all : ∀(h : Hash) (sk : SecretKey), (∀m : Message,sign h sk m≠none) →
       evalWithAnswerFn h (s.everyMessageSucceeds sk)=true) : s.Completeness := by
  intro sk
  let run:=s.everyMessageSucceeds sk
  let check : FinHash→Bool := fun t=>evalWithAnswerFn (extend ∅ t) run
  have hlaw : 𝒮[withRandomOracle run]=𝒮[check <$> drawTable] := by
    rw [withRandomOracle,map_eq_bind_pure_comp];exact eager run (bounded sk) ∅
  change 1-FAILURE≤Pr[=true | withRandomOracle run]
  rw [←probEvent_eq_eq_probOutput,event_eq_of_law hlaw,probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  refine (probEvent_mono (q:=fun t=>∃m : Message, sign (extend ∅ t) sk m=none) ?_).trans (law sk)
  intro t _ fail
  by_contra ng
  apply fail;apply all
  intro m notFound;exact ng ⟨m,notFound⟩

private theorem kg_price (count : Nat) (bound : count≤395087) :
 (2:ENNReal)^((COMPRESSION_TAIL_PARAMETER:ℝ)*count/BUDGET_KEYGEN)≤(2:ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  rw [←ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  change (16:ℝ)*(count:ℝ)/395263≤16
  have b : (count:ℝ)≤395087 := by exact_mod_cast bound
  linarith

theorem budgets_of_law (s : Submission) (law : MomentLaw)
    (bounded : ∀sk m,AllQueriesBounded (s.honest sk m))
    (kg : ∀h sk m,(evalWithAnswerFn h (s.honest sk m)).compressions .keygen≤395087)
    (sg : ∀h sk m,(evalWithAnswerFn h (s.honest sk m)).compressions .sign≤signUpper h sk m) :
    s.CompressionBudgets := by
  intro sk op budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le;intro m
  rw [withRandomOracle,expectation_eq_of_law (eager _ (bounded sk m) ∅),expectation_bind]
  simp only [expectation_pure]
  cases op <;> simp only [Program.budget,Option.some.injEq,reduceCtorEq] at hb
  · subst budget;apply expectedValue_le_of_le;intro t;exact kg_price _ (kg _ _ _)
  · subst budget;apply (expectedValue_mono drawTable _).trans (law sk m)
    intro t;apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    have ex : (((evalWithAnswerFn (extend ∅ t) (s.honest sk m)).compressions .sign):ℝ)≤
      (signUpper (extend ∅ t) sk m:ℝ) := by exact_mod_cast sg (extend ∅ t) sk m
    change (16:ℝ)*_/3744996≤16*_/3744996
    linarith

#print axioms completeness_of_law
#print axioms budgets_of_law
end ShrincsGolfCandidate.Caps2833.Logical.OracleLaw
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.FailurePrice
open ShrincsGolf F5_2871.Completeness
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem hash_tail : ((1-217325/(2:ℝ)^34)^(2^25:Nat)) ≤ 1/(2:ℝ)^(512:Nat) := by
   let p:ℝ:=217325/2^34
   have h : Real.log 2*512≤(2^25:ℝ)*p := by dsimp [p];nlinarith only [Real.log_two_lt_d9.le]
   calc
    _ ≤ Real.exp (-p)^(2^25:Nat) := by
      apply pow_le_pow_left₀ (by norm_num) _ _
      have e:=Real.add_one_le_exp (-p)
      change 1-p≤_;linarith
    _ = Real.exp (((2^25:Nat):ℝ)*(-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(512*Real.log 2)) := by apply Real.exp_le_exp.mpr;push_cast;linarith
    _ = _ := by rw [Real.exp_neg,show (512:ℝ)*Real.log 2=((512:Nat):ℝ)*Real.log 2 from rfl,Real.exp_nat_mul,Real.exp_log (by norm_num)];ring

theorem total : ((2^256:Nat):ENNReal)*(1/(2:ENNReal)^(512:Nat))+
 ((170724950016:Nat):ENNReal)*(1072632/(2:ENNReal)^(186:Nat))≤FAILURE := by
   unfold FAILURE
   apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
   simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one,Nat.cast_pow,Nat.cast_ofNat]
   norm_num


end ShrincsGolfCandidate.Caps2833.Logical.FailurePrice
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.FailureAssembly
open ShrincsGolf F5_2871.Completeness OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem union {A : Type} [Fintype A] (e : A→FinHash→Prop) (fee : ENNReal)
   (per : ∀a,Pr[e a | drawTable]≤fee) :
    Pr[fun t=>∃a,e a t | drawTable]≤(Fintype.card A:ENNReal)*fee := by
   classical
   have eq : (fun t=>∃a,e a t)=(fun t=>∃a,a∈(Finset.univ:Finset A) ∧ e a t) := by simp
   rw [eq]
   refine (probEvent_exists_finset_le_sum Finset.univ drawTable e).trans ?_
   exact (Finset.sum_le_sum (fun a _=>per a)).trans_eq (by simp [nsmul_eq_mul])

theorem assembly (root : Hash→SecretKey→Position→Dig)
   (canonical : ∀h sk m f,Forest.sign h sk m=some f→f.claim=root h sk f.decode.position)
   (salt : ∀sk m,Pr[fun h=>Forest.sign (extend ∅ h) sk m=none | drawTable]≤1/(2:ENNReal)^(512:Nat))
   (site : ∀sk p,Pr[fun t=>let h:=extend ∅ t;CoarseLaw.late h (start h sk) p (root h sk p) | drawTable]≤1072632/(2:ENNReal)^(186:Nat)) :
 OracleLaw.FailureLaw := by
   intro sk
   let f:=fun (m : Message) (t : FinHash)=>Forest.sign (extend ∅ t) sk m=none
   let w:=fun (p : Position) (t : FinHash)=>let h:=extend ∅ t;CoarseLaw.late h (start h sk) p (root h sk p)
   have incl : ∀t,(∃m : Message,sign (extend ∅ t) sk m=none)→(∃m,f m t) ∨ ∃p,w p t :=
      fun t=>CoarseLaw.bad_message _ _ _ (canonical _ sk)
   apply (probEvent_mono (q:=fun t=>(∃m,f m t) ∨ ∃p,w p t) (fun t _ h=>incl t h)).trans
   apply (probEvent_or_le drawTable _ _).trans
   have h:=add_le_add (union f _ (salt sk)) (union w _ (site sk))
   have cm : Fintype.card Message=2^256:=by simp [Message,Bytes]
   have cp : Fintype.card Position=170724950016:=by simp [Position,F5Caps2833.Address.Position]
   rw [cm,cp] at h;exact h.trans FailurePrice.total

#print axioms assembly
end ShrincsGolfCandidate.Caps2833.Logical.FailureAssembly
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MeanToLaw
open ShrincsGolf F5_2871.Completeness OracleComp OracleSpec OracleComp.EvalDist ScanMoment
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000

theorem finite {A : Type} [Fintype A] [Nonempty A] [SampleableType A]
    (f : A→ℚ) (pos : ∀a,0≤f a) :
 expectedValue ($ᵗ A : ProbComp A) (fun x=>ENNReal.ofReal (f x:ℝ))=ENNReal.ofReal (avg f:ℝ) := by
   have h : 0<(Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
   rw [expectedValue_def,tsum_fintype]
   simp only [probOutput_uniformSample,←Finset.mul_sum]
   unfold avg
   simp only [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,ENNReal.ofReal_div_of_pos h,ENNReal.ofReal_natCast]
   rw [ENNReal.ofReal_sum_of_nonneg (fun a _=>by exact_mod_cast pos a),div_eq_mul_inv,mul_comm]

theorem table (f : FinHash→ℚ) (pos : ∀a,0≤f a) :
 expectedValue drawTable (fun x=>ENNReal.ofReal (f x:ℝ))=ENNReal.ofReal (avg f:ℝ) := by
   letI : SampleableType FinHash:=tableSampler
   exact finite f pos

theorem value (n : Nat) :
 OracleLaw.value n=ENNReal.ofReal ((2:ℝ)^((16:ℝ)*n/3744996)) := by
   rw [←ENNReal.ofReal_rpow_of_nonneg (x:=2) (by norm_num) (by positivity)]
   norm_num [OracleLaw.value]

theorem moment (prices : SecretKey→Message→FinHash→ℚ)
    (bound : ∀sk m t,(2:ℝ)^((16:ℝ)*signUpper (extend ∅ t) sk m/3744996)≤(prices sk m t:ℝ))
    (above : ∀sk m,avg (prices sk m)≤65536) : OracleLaw.MomentLaw := by
   intro sk m
   have pos (t : FinHash) : 0≤prices sk m t := by
      have q: (0:ℝ)≤(prices sk m t:ℝ) := (by positivity : 0≤(2:ℝ)^((16:ℝ)*signUpper (extend ∅ t) sk m/3744996)).trans (bound sk m t)
      exact_mod_cast q
   calc
    _ ≤ expectedValue drawTable (fun t=>ENNReal.ofReal (prices sk m t:ℝ)) := by
      apply expectedValue_mono;intro t;rw [value];exact ENNReal.ofReal_le_ofReal (bound sk m t)
    _ = _ := table _ pos
    _ ≤ ENNReal.ofReal 65536 := ENNReal.ofReal_le_ofReal (by exact_mod_cast above sk m)
    _ = _ := by norm_num

#print axioms table
#print axioms moment
end ShrincsGolfCandidate.Caps2833.Logical.MeanToLaw
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.WorkPrice
open ShrincsGolf F5Caps2833 MomentArithmetic F5_2871.Completeness
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

def children (h : Hash) (sk : SecretKey) (f : Forest.Signed) : Fin 4 → Dig :=
 ![f.claim,rootAt h (start h sk) f.decode.position 0,rootAt h (start h sk) f.decode.position 1,
   rootAt h (start h sk) f.decode.position 2]

noncomputable def bills (h : Hash) (sk : SecretKey) (f : Forest.Signed) : ℚ :=
 ∏l : Fin 4,R^wotsReads h sk f.decode.position l (children h sk f l)

noncomputable def price (h : Hash) (sk : SecretKey) (msg : Message) : ℚ :=
 match Forest.sign h sk msg with
 | none => R^(2^25)*R
 | some f => R^f.trials * MomentPrice.detCap (route f.decode.position) * bills h sk f

noncomputable def cost (n : Nat) := (2:ℝ)^((16:ℝ)*n/3744996)
theorem cost_add (n m : Nat) : cost (n+m)=cost n*cost m := by
  unfold cost;rw [Nat.cast_add,←Real.rpow_add (by norm_num : (0:ℝ)<2)];congr 1;ring

theorem one (n : Nat) : cost n≤(R:ℝ)^n := by
  induction n with
  | zero=>simp [cost]
  | succ n ih=>
    rw [cost_add,pow_succ]
    apply mul_le_mul ih _ (by unfold cost;positivity) (by exact_mod_cast (show 0≤R^n from pow_nonneg (by decide +kernel) _))
    simpa [cost] using MomentPrice.step

theorem one_bill (h : Hash) (sk : SecretKey) (msg : Message) :
  cost (signUpper h sk msg)≤(price h sk msg:ℝ) := by
  cases b:Forest.sign h sk msg with
  | none=>
    simp only [signUpper,b,price,Rat.cast_mul,Rat.cast_pow]
    have inc (n : Nat) : cost (1+n)≤(R:ℝ)^n*(R:ℝ) := by
       rw [Nat.add_comm 1 n,←pow_succ];exact one _
    exact inc _
  | some f=>
    let p:=f.decode.position
    let a:=wotsReads h sk p 0 (children h sk f 0)
    let e:=wotsReads h sk p 1 (children h sk f 1)
    let c:=wotsReads h sk p 2 (children h sk f 2)
    let d:=wotsReads h sk p 3 (children h sk f 3)
    have fixed : cost (Count.fixed (route p))≤(MomentPrice.detCap (route p):ℝ):=MomentPrice.fixed_real (route p)
    have positiveR : (0:ℝ)≤(R:ℝ):=by exact_mod_cast (show 0≤R by decide +kernel)
    have positiveCap : (0:ℝ)≤(MomentPrice.detCap (route p):ℝ) := by exact_mod_cast (show 0≤MomentPrice.detCap (route p) by cases route p <;> decide +kernel)
    have da:0≤cost a:=by unfold cost;positivity
    have de:0≤cost e:=by unfold cost;positivity
    have dc:0≤cost c:=by unfold cost;positivity
    have dd:0≤cost d:=by unfold cost;positivity
    have dr:0≤cost f.trials:=by unfold cost;positivity
    simp only [signUpper,b,price]
    change cost (Count.fixed (route p)+f.trials+a+e+c+d)≤_
    simp only [cost_add]
    simp only [bills,Fin.prod_univ_four,Rat.cast_mul,Rat.cast_pow]
    change _≤(R:ℝ)^f.trials * (MomentPrice.detCap (route p):ℝ) * ((R:ℝ)^a*(R:ℝ)^e*(R:ℝ)^c*(R:ℝ)^d)
    rw [mul_comm ((R:ℝ)^f.trials)]
    calc
     _ ≤ (MomentPrice.detCap (route p):ℝ)*(R:ℝ)^f.trials*(R:ℝ)^a*(R:ℝ)^e*(R:ℝ)^c*(R:ℝ)^d := by
       gcongr <;> first | exact fixed | apply one | positivity | assumption
     _ = _ := by ring

#print axioms one_bill
end ShrincsGolfCandidate.Caps2833.Logical.WorkPrice
end
