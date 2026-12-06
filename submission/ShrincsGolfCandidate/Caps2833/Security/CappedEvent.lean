import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.PhysicalEvent

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.QueryLimit
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem len_reads {A:Type} (p:OracleComp HashSpec A) (h:Hash) : (SecretRead.reads h p).length=calls h p := by
  induction p using OracleComp.inductionOn with
  | pure x=>rfl
  | query_bind q t ih=>change (SecretRead.reads h (t (h q))).length+1=1+calls h (t (h q));rw [ih];omega

def answer (o:Option Bool):Bool:=o.getD false

theorem capped_fixed (p:Seeds→Family→OracleComp World Bool) (z:Seeds) (l:Family) (h:Hash) (Q:Nat) :
  Pr[fun t=>win Q t=true | simulateQ (fixed h) (count (p z l) 0)] =
  Pr[fun g=>answer (evalWithAnswerFn h (stop (g (z,l)) Q))=true | draw p] := by
  have e:=law p z l h (fun u=>pure (u.1,u.2.length))
  have trace : (fun t:Bool×List Query=>(t.1,t.2.length)) <$> WorldTape.trace h (p z l)=
      simulateQ (fixed h) (count (p z l) 0) := by
      change _=(F5_2871.SecTransfer.fixedRun h (p z l)).run 0
      simpa only [Nat.zero_add] using trace_count h (p z l) 0
  simp only [←map_eq_pure_bind,trace,len_reads] at e
  have law:=congrArg (fun μ=>Pr[fun a=>win Q a=true | μ]) e.symm
  simp only [probEvent_evalSPMF,probEvent_map,Function.comp_def] at law
  rw [law]
  apply congrArg (fun P=>Pr[P | draw p]);funext g
  rw [stop_eval];by_cases cost:calls h (g (z,l))≤Q <;> simp [cost,win,answer]

def capped (g:Prepared Bool) (Q:Nat) : Prepared (Option Bool) := fun z=>stop (g z) Q

private theorem mean_nonneg {A:Type} [Fintype A] (f:A→ℚ) (pos:∀a,0≤f a) : 0≤mean f :=
   div_nonneg (Finset.sum_nonneg (fun a _=>pos a)) (Nat.cast_nonneg _)

variable (D:Finset Query) (inc:∀k x,JointCells.loc k x∈D)

private theorem trial_rate {A:Type} (p:ProbComp A) (hit:A→Bool) :
   Pr[fun a=>hit a=true | p]=expectedValue p (fun a=>liftRate (indicator (hit a))) := by
   simp only [probEvent_eq_tsum_ite,expectedValue]
   apply tsum_congr;intro a
   cases he:hit a <;> simp [he,indicator,liftRate]

theorem capped_average (p:Seeds→Family→OracleComp World Bool) (Q:Nat) :
   tableEvent D inc (fun z l=>count (p z l) 0) (win Q)=
     expectedValue (draw p) (fun g=>liftRate (real D inc (capped g Q) answer)) := by
   let f (sk:SecretKey) (t:D→Digest) (g:Prepared Bool) :=
      indicator (answer (evalWithAnswerFn (PacketHybrid.extend D t)
         ((capped g Q) (readSeeds D inc (Salt.halves sk) t,readFamily D inc (Salt.halves sk) t))))
   have pos sk t g : 0≤f sk t g:=by unfold f indicator;split <;> decide
   unfold tableEvent
   simp_rw [capped_fixed p,trial_rate]
   change expectedValue _ (fun sk=>expectedValue _ (fun t=>expectedValue (draw p) (fun g=>liftRate (f sk t g))))=_
   have step (sk:SecretKey):expectedValue ($ᵗ (D→Digest)) (fun t=>expectedValue (draw p) (fun g=>liftRate (f sk t g)))=
      expectedValue (draw p) (fun g=>liftRate (mean (fun t=>f sk t g))) := by
     rw [CoinFamily.flip];congr 1;funext g;exact uniform _ (fun t=>pos sk t g)
   simp only [step]
   rw [CoinFamily.flip]
   congr 1;funext g
   exact uniform _ (fun sk=>mean_nonneg _ (fun t=>pos sk t g))

theorem adaptive_bound (p:Seeds→Family→OracleComp World Bool) (Q:Nat) :
   tableEvent D inc (fun z l=>count (p z l) 0) (win Q) ≤
     expectedValue (draw p) (fun g=>liftRate (ideal D (capped g Q) answer+invoice)) := by
  rw [capped_average];apply expectedValue_mono;intro g
  exact lift_mono (finite_joint D inc (fun z l=>(capped g Q) (z,l)) answer)

theorem capped_charge (g:Prepared Bool) (z:Seeds) (l:Family) (h:Hash) (Q:Nat) :
  charged h ((capped g Q) (z,l))≤(Q:ℚ)/(2:ℚ)^128 := by
  let rs:=SecretRead.reads h (stop (g (z,l)) Q)
  have cap:rs.length≤Q:=bounded h (g (z,l)) Q
  have probes:=(Salt.probes_disjoint rs).trans cap
  exact div_le_div_of_nonneg_right (by exact_mod_cast probes) (by positivity)

#print axioms capped_charge
#print axioms capped_fixed
#print axioms adaptive_bound
end
end ShrincsGolfCandidate.Caps2833.Security.QueryLimit
