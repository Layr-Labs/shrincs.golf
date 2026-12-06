import ShrincsGolfCandidate.Caps2833.Security.NarrowTerminal
import ShrincsGolfCandidate.Caps2833.TreeCharges
import ShrincsGolfCandidate.Caps2833.Arithmetic.Fees
import ShrincsGolfCandidate.Caps2833.Logical.Coordinates
import ShrincsGolfCandidate.Caps2833.Signer.AllBounded
import ShrincsGolfCandidate.Caps2833.Security.KeyArmed

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

private def baseBills : Bills
 | .keygen,_=>393497
 | .sign,_=>0
 | .verify,_=>0

private theorem floor_entries (runs:Runs) (h:Hash) : EntryRefines h submission (GameLog.entries h baseBills) := by
  intro p i
  cases p with
  | keygen=>exact ⟨runs.key h i,((TreeCharges.keygen_cost h i).1.symm.le.trans (runs.keyCalls h i))⟩
  | sign=>rcases i with ⟨sk,m⟩;exact ⟨runs.sign h sk m,Nat.zero_le _⟩
  | verify=>rcases i with ⟨m,pk,b⟩;exact ⟨runs.verify h m pk b,Nat.zero_le _⟩

/-- The measured physical forgery event is empty below the actual key-generation
charge, so the fixed packet discrepancy is absorbed only when Q is positive. -/
theorem below_keygen (runs:Runs) (a:Adversary sizes) (Q:Nat) (small:Q<393497) :
  Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a]=0 := by
  apply le_antisymm _ zero_le
  refine (idealExperiment_dom submission (fun h=>GameLog.entries h baseBills) (floor_entries runs) a ∅ Q).trans ?_
  unfold idealExperiment
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun g=>le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq (by simp [expectedValue])
  intro r hr wins
  exact (not_le_of_gt small) ((specGame_keygen_cost _ _ a 393497 (fun _=>le_rfl) r hr).trans wins.2)

#print axioms below_keygen
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
end

section
namespace ShrincsGolfCandidate.Caps2833.Security
open F5Caps2833.Fees
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

/-- Once a successful counted run has paid for physical key generation, the
per-read margin also absorbs the entire all-message failure event once. -/
theorem global_allowance (Q:Nat) (hq:393497≤Q) :
    (Q:ℚ)*(merkle+merkle^2+parentFee*occupancy/1390)+allGroups+1/2^128 ≤ (Q:ℚ)/2^127 := by
   let m : ℚ := 1/2^127-(merkle+merkle^2+parentFee*occupancy/1390)
   have hm : 0≤m := by decide +kernel
   have first : allGroups+1/2^128≤393497*m := by decide +kernel
   have h:=first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (393497:ℚ)≤Q) hm)
   dsimp only [m] at h
   linarith

#print axioms global_allowance
end ShrincsGolfCandidate.Caps2833.Security
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871
open Completeness (BoundedQuery FinHash bounded drawTable)
open SecPlanting (structuredQueries mem_structuredQueries)
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Extra (E:Finset Query):={q:E//6≤q.1.1}
private def includeQuery (E:Finset Query) (all:structuredQueries⊆E) (q:BoundedQuery):E :=
 ⟨⟨q.1.val,q.2⟩,all ((mem_structuredQueries _).2 (Nat.lt_trans q.1.isLt (by decide)))⟩

private def split (E:Finset Query) (all:structuredQueries⊆E) :
 (E→BitVec 256)≃FinHash×(Extra E→BitVec 256) where
 toFun f:=(fun q=>f (includeQuery E all q),fun q=>f q.val)
 invFun v:=fun q=>if h:q.val.1<6 then v.1 (bounded q.val h) else v.2 ⟨q,by omega⟩
 left_inv f:=by
  funext q
  change (if h:q.val.1<6 then _ else _)=_
  split <;>rfl
 right_inv v:=by
  apply Prod.ext
  · funext q;rcases q with ⟨n,b⟩;change (if h:n.val<6 then _ else _)=_
    rw [dif_pos n.isLt];rfl
  · funext q;change (if h:q.val.val.1<6 then _ else _)=_
    rw [dif_neg (Nat.not_lt.mpr q.2)]

private theorem equal_on_short {A:Type} (p:OracleComp HashSpec A) (safe:Spec.AllQueriesBounded p)
 (a b:Hash) (same:∀q:Query,q.1<6→a q=b q) :evalWithAnswerFn a p=evalWithAnswerFn b p:=by
  induction p using OracleComp.inductionOn with
  | pure x=>rfl
  | query_bind q tail ih=>
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,show evalWithAnswerFn a (liftM (HashSpec.query q))=a q from simulateQ_spec_query a q,
        show evalWithAnswerFn b (liftM (HashSpec.query q))=b q from simulateQ_spec_query b q,same q safe.1]
    exact ih _ (safe.2 _)

private theorem signer (E:Finset Query) (all:structuredQueries⊆E) (f:E→BitVec 256) (sk:SecretKey) (m:Message):
 Logical.sign (SecTransfer.extend E ∅ f) sk m = Logical.sign (Completeness.extend ∅ ((split E all f).1)) sk m:=by
 rw [←Signer.sign_eval,←Signer.sign_eval]
 apply equal_on_short _ (Signer.Bounds.sign sk m);intro q hq
 have inside:=all ((mem_structuredQueries q).2 (by omega))
 simp only [SecTransfer.extend,Completeness.extend,QueryCache.empty_apply,Option.getD_none,dif_pos inside,dif_pos hq]
 rfl

/-- The measured adversary may use extra, arbitrarily long SHA requests. Their
presence in its finite eager table leaves the price of any failed signature
unchanged, even when the adversary chooses the message after earlier answers. -/
theorem actual_failure (E:Finset Query) (all:structuredQueries⊆E) (sk:SecretKey):
 Pr[fun f:E→BitVec 256=>∃m:Message,Logical.sign (SecTransfer.extend E ∅ f) sk m=none | $ᵗ (E→BitVec 256)] ≤ FAILURE :=by
 let good :=fun f:FinHash=>∃m:Message,Logical.sign (Completeness.extend ∅ f) sk m=none
 have eq : (fun f:E→BitVec 256=>∃m:Message,Logical.sign (SecTransfer.extend E ∅ f) sk m=none) =
       good ∘ (Prod.fst ∘ split E all) :=funext fun f=>propext (exists_congr (fun m=>by rw [signer E all f sk m];rfl))
 have iso:=evalSPMF_map_bijective_uniform_cross _ (split E all) (split E all).bijective
 have projection : 𝒮[(Prod.fst ∘ split E all) <$> ($ᵗ (E→BitVec 256))] = 𝒮[drawTable] :=by
  calc _ = 𝒮[Prod.fst <$> ((split E all) <$> ($ᵗ (E→BitVec 256)))] :=by simp only [Functor.map_map,Function.comp_def]
       _ = 𝒮[Prod.fst <$> ($ᵗ (FinHash × (Extra E→BitVec 256)))] :=by simp only [evalSPMF_map,iso]
       _ = _ :=evalSPMF_map_fst_uniformSample_prod
 rw [eq,←probEvent_map,probEvent_def,projection,←probEvent_def]
 exact Logical.all_messages_failure sk

#print axioms actual_failure
end
end ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog SharedCoins F5_2871.SecTransfer
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- The signing API has one failed-return branch. The transformed public
adversary aborts on that branch before seeing any further oracle replies. -/
def stop (p:OracleComp API (Option (Forgery sizes))):OracleComp API (Option (Forgery sizes)):=
 OracleComp.construct pure (fun q _ next=>match q with
 | .inl r=>API.query (.inl r) >>= next
 | .inr m=>do let v←API.query (.inr m);match v with | none=>pure none | some sig=>next (some sig)) p

def cleanPlan (plan:Plan):Plan:=fun pk=>stop (plan pk)

theorem same (h:Hash) (sign:CountedSig) (all:∀m,(sign m).1≠none) (p:OracleComp API (Option (Forgery sizes)))
 (s:CounterState): SharedCoins.run (reply h sign) (stop p) s=SharedCoins.run (reply h sign) p s:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>exact ih (h r) _
   | inr m=>
     obtain ⟨v,hv⟩:=Option.ne_none_iff_exists'.mp (all m)
     simp only [stop,construct_query_bind,SharedCoins.run,reply,hv]
     exact ih (some v) _

theorem actual_trial (h:Hash) (sk:SecretKey) (all:∀m,Logical.sign h sk m≠none) (bill:Bills) (plan:Plan) :
 trial h (GameLog.entries h bill) sk (cleanPlan plan) 0=trial h (GameLog.entries h bill) sk plan 0:=by
 unfold trial
 change finish _ _ (SharedCoins.run (reply h (fun m=>GameLog.entries h bill .sign (sk,m))) (stop _) _)=_
 exact congrArg (finish (GameLog.entries h bill) (Logical.keygen h sk))
    (same h (fun m=>GameLog.entries h bill .sign (sk,m)) all (plan (Logical.keygen h sk)) _)

#print axioms actual_trial
end
end ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
end
