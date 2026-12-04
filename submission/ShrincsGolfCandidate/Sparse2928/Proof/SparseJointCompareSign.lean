import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignBranch
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignLinks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCostMonotone
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity JointIdeal
open V3.SecPlanting (Words)
open scoped ENNReal
set_option maxHeartbeats 490000
set_option maxRecDepth 10000
attribute [local irreducible] PublicSign.sign
variable {E:Finset Query}

noncomputable def idealAfterSign {α : Type}(t:Tables E)(m:Message)(k:Option Wire.Signature→OracleComp Play α)
    (s:Running)(u:Nat)(tr:List Query)(h:Hash):=
  let y:=evalWithAnswerFn h (PublicSign.sign t.key m)
  idealRun h t.key (k y) (u+SecTransfer.calls h (PublicSign.sign t.key m)) (⟨m,y⟩::s.log) tr

private theorem ideal_move {α:Type}(h:Hash)(sk:SecretKey)(q:Play.Domain)(k:Play.Range q→OracleComp Play α)
    (u:Nat)(log:GameLog)(tr:List Query):
    idealRun h sk (Play.query q >>= k) u log tr=idealAnswer h sk q >>= fun y=>
      idealRun h sk (k y) (u+idealCost h sk q) (addLog q y log) (addTrace q tr):=by
  rw [idealRun,construct_query_bind]
  rfl

theorem eager_sign {α : Type}(t:Tables E)(memo:QueryCache HashSpec)(s:Running)(m:Message)
    (k:Option Wire.Signature→OracleComp Play α)(u:Nat)(tr:List Query):
    eager t memo (Play.query (.inr m) >>= k) u s tr =
      ($ᵗ Words E) >>= fun w=>idealAfterSign t m k s u tr (t.complete memo w):=by
  unfold eager
  apply bind_congr
  intro w
  rw [ideal_move _ _ (.inr m) k u s.log tr]
  simp only [idealAnswer,pure_bind]
  rfl

private theorem compare_installed {α:Type}(t:Tables E)(Q:Nat)(P:α→GameLog→Prop)(event:Outcome α→Prop)
    (m:Message)(row:SparseAdvance.Row)(k:Option Wire.Signature→OracleComp Play α)(ih:∀ y,Comparison t Q P event (k y))
    (memo:QueryCache HashSpec)(d:SparseAdvance.State)(s:Running)(u:Nat)(tr:List Query)
    (coh:SparseAdvance.Coherent d)(inv:JointOpening.DigestMemo t.key memo d)(entry:d.signed m=some row)
    (valid:Sound t.lo s.shadow.seen)(sync:Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen)
    (later:∀w,Links t memo d (signNext t memo w s m row))(credit:Q≤u+s.credit.left):
    Pr[CutWin P Q|($ᵗ Words E) >>= fun w=>idealAfterSign t m k s u tr (t.complete memo w)]≤
      Pr[event|afterRead t s m k row d false]:=by
  let w0:Words E:=fun _=>0
  let h0:=t.complete memo w0
  let y:=evalWithAnswerFn h0 (PublicSign.sign t.key m)
  let fee:=(SignCredit.charged h0 t.key (rowResult row)).length
  have actual (w:Words E):fee≤SecTransfer.calls (t.complete memo w) (PublicSign.sign t.key m):=by
    have fixed:=charged_length_fixed t memo d s inv coh m row entry valid sync w0 w
    exact fixed.le.trans (SignCredit.installed t.key t.lower t.upper t.normal E memo w d coh inv m row entry
      s.hist s.shadow.seen valid sync false).1
  by_cases enough:fee≤s.credit.left
  · have blind:=afterRead_good t memo d s inv coh m row entry valid sync w0 k enough
    rw [blind]
    have nextCredit:Q≤(u+fee)+(signNext t memo w0 s m row).credit.left:=by change Q≤u+fee+(s.credit.left-fee);omega
    apply le_trans _ (ih y memo d (u+fee) (signNext t memo w0 s m row) tr (later w0) nextCredit)
    unfold eager
    rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
    apply expectedValue_mono
    intro w
    have same:evalWithAnswerFn (t.complete memo w) (PublicSign.sign t.key m)=y:=
      row_signature_stable t.key t.lower t.upper t.normal E m row d d coh coh memo memo inv inv w w0 entry entry
    unfold idealAfterSign
    dsimp only
    rw [same]
    exact ideal_cost_antitone _ _ (k y) (u+fee) _ Q _ tr P (Nat.add_le_add_left (actual w) u)
  · rw [probEvent_bind_eq_expectedValue]
    have drop (w:Words E):Pr[CutWin P Q|idealAfterSign t m k s u tr (t.complete memo w)]=0:=by
      apply over_budget
      have bound:=actual w
      omega
    simp only [drop,SecCoverage.mean_const,zero_le]

theorem compare_sign {α:Type}(t:Tables E)(Q:Nat)(P:α→GameLog→Prop)(event:Outcome α→Prop)(allBad:Includes t event)
    (m:Message)(k:Option Wire.Signature→OracleComp Play α)(ih:∀y,Comparison t Q P event (k y)):
    Comparison t Q P event (Play.query (.inr m) >>= k):=by
  intro memo d u s tr links credit
  rw [eager_sign]
  by_cases full:LIFETIME≤s.log.length
  · rw [probEvent_bind_eq_expectedValue]
    have drop (w:Words E):Pr[CutWin P Q|idealAfterSign t m k s u tr (t.complete memo w)]=0:=by
      apply over_lifetime
      simp only [List.length_cons]
      omega
    simp only [drop,SecCoverage.mean_const,zero_le]
  · have valid:Sound t.lo s.shadow.seen:=(links.circuit t.normal).seen
    cases entry:d.signed m with
    | some row=>
      rw [exec_sign_repeat t s m k d full row entry]
      exact compare_installed t Q P event m row k ih memo d s u tr links.digestOK links.memo_agrees entry
        valid links.synced (links_sign_repeat t memo d s links m row entry) credit
    | none=>
      rw [exec_sign_fresh t s m k d full entry]
      apply JointOpening.compare_fresh_sign t.key t.base E t.all memo d links.memo_agrees m entry
        (fun _ _ h=>idealAfterSign t m k s u tr h)
        (fun row=>afterRead t s m k row (SparseAdvance.install d m row) (freshFlag d m row)) _ _
      · intro raw hit
        have flag:freshFlag d m (SparseAdvance.effective d m raw)=true:=
          @decide_eq_true _ (Classical.propDecidable _) ⟨entry,hit⟩
        rw [flag]
        exact afterRead_bad t s m k _ _ event allBad
      · intro raw safe
        let row:=SparseAdvance.effective d m raw
        have flag:freshFlag d m row=false:=@decide_eq_false _ (Classical.propDecidable _) (fun h=>safe h.2)
        change _≤Pr[_|afterRead t s m k row (SparseAdvance.install d m row) (freshFlag d m row)]
        rw [flag]
        apply compare_installed t Q P event m row k ih
        · exact SparseAdvance.install_coherent links.digestOK m row
        · exact links.memo_agrees.installed m row
        · exact Function.update_self ..
        · exact valid
        · exact links.synced
        · exact links_sign_fresh t memo d s links m row entry (SparseAdvance.install_extends d m raw safe)
        · exact credit
end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.compare_sign
