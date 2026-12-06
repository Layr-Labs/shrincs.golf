import ShrincsGolfCandidate.Caps2833.Security.JournalSaltPrice

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open F5_2871.SecCoverage (mean_indicator)
open AdaptiveBalance
open scoped ENNReal Classical
open private expectedValue_bind expectedValue_pure expectedValue_const same_mean from ShrincsGolfCandidate.Caps2833.Security.Ledger
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
attribute [local instance] Journal.vertex_finite Journal.vert_dec Journal.table_type Journal.label_sampler

def survives (t:Table Vertex)(h:Hash)(v:Option Bool×Log):Prop:=
  v.2.machine.bad=false ∧ v.1=some true ∧ ¬∃q∈v.2.machine.qs,Hydrate.digestRisk t (Hydrate.forestRoot t) h q

theorem survives_iff {E:Finset Query}(rows:withinRow E)(t:Table Vertex)(g:Raw E)(z:SeedTable)(plan:SharedCoins.Plan)(Q:Nat):
    let p:=Issued.completeGame z plan
    survives t (rawHash E g) (atomEval (rawHash E g) z (active E t (auxOf g) plan Q)) ↔
      Journal.clean (Hazard.eval g (Hazard.whole E t p Q)) ∧ ¬Journal.digestSeen E t p Q g:=by
  obtain ⟨v,q,_,bad⟩:=actual t g z rows plan Q
  dsimp only
  unfold survives Journal.clean Journal.digestSeen
  rw [←bad,←v,←q]
  exact ⟨fun ⟨x,y,h⟩=>⟨⟨x,y⟩,h⟩,fun ⟨⟨x,y⟩,h⟩=>⟨x,y,h⟩⟩

/-- An event read entirely from the returned log has the exact same
probability on the initial tables and on the deferred, adaptive session. -/
theorem event_law (E:Finset Query)(rows:withinRow E)(t:Table Vertex)(plan:SharedCoins.Plan)(Q:Nat)
    (R:Option Bool×Log→Prop):
    expectedValue ($ᵗ SeedTable) (fun z=>Pr[fun g:Raw E=>R (atomEval (rawHash E g) z (active E t (auxOf g) plan Q))|$ᵗ Raw E])=
    expectedValue ($ᵗ Aux E) (fun u=>Pr[fun o=>R o.result|session E t plan Q u]):=by
  let k:=fun (_:SeedTable)(_ :Hash)(_ :Aux E)(v:Option Bool×Log)=>(pure v:ProbComp (Option Bool×Log))
  let Φ:=fun v:Option Bool×Log=>if R v then (1:ENNReal) else 0
  have law:=same_mean (joint E rows t plan Q k) Φ
  simp only [k,Φ,expectedValue_bind,expectedValue_pure,expectedValue_const] at law
  simpa only [mean_indicator] using law

def SignImplication (E:Finset Query)(plan:SharedCoins.Plan)(Q:Nat)(R:Option Bool×Log→Prop):Prop:=
  ∀(t:Table Vertex)(g:Raw E)(z:SeedTable),let h:=rawHash E g;let v:=atomEval h z (active E t (auxOf g) plan Q)
    survives t h v→R v

def ReceiptBound (E:Finset Query)(plan:SharedCoins.Plan)(Q:Nat)(R:Option Bool×Log→Prop):Prop:=
  ∀(t:Table Vertex)(u:Aux E),Pr[fun o=>R o.result ∧ o.flagged=false|session E t plan Q u]≤(Q:ENNReal)*Journal.occupancyFee

theorem remaining_of_receipt (E:Finset Query)(rows:withinRow E)(plan:SharedCoins.Plan)(Q:Nat)(R:Option Bool×Log→Prop)
    (issued:SignImplication E plan Q R)(bound:ReceiptBound E plan Q R):Journal.remaining E plan Q:=by
  let fee:=fun (z:SeedTable)(t:Table Vertex)=>expectedValue (billed t (Journal.program E (Issued.completeGame z plan) Q))
      (fun v=>Journal.saltFee v.1.1.2)
  let n:=(Q:ENNReal)*Journal.occupancyFee
  have one (t:Table Vertex):expectedValue ($ᵗ SeedTable) (fun z=>Journal.pending E t (Issued.completeGame z plan) Q)≤
      expectedValue ($ᵗ SeedTable) (fun z=>fee z t)+n:=by
    have recog (z:SeedTable):Journal.pending E t (Issued.completeGame z plan) Q≤
        Pr[fun g:Raw E=>R (atomEval (rawHash E g) z (active E t (auxOf g) plan Q))|$ᵗ Raw E]:=by
      apply probEvent_mono;intro g _ hg
      exact issued t g z ((survives_iff rows t g z plan Q).mpr hg)
    refine (expectedValue_mono _ recog).trans ?_
    rw [event_law E rows t plan Q R]
    have split (u:Aux E):Pr[fun o=>R o.result|session E t plan Q u]≤Pr[fun o=>o.flagged=true|session E t plan Q u]+n:=by
      apply (probEvent_mono (q:=fun o=>o.flagged=true ∨ (R o.result ∧ o.flagged=false)) _).trans
      · exact (probEvent_or_le ..).trans (add_le_add le_rfl (bound t u))
      · intro o _ hr;cases h:o.flagged with
        | false=>exact Or.inr ⟨hr,rfl⟩
        | true=>exact Or.inl rfl
    refine (expectedValue_mono _ split).trans ?_
    rw [expectedValue_add,expectedValue_const]
    exact add_le_add (flag_fee E rows t plan Q) le_rfl
  change Journal.averaged (fun z t=>Journal.pending E t (Issued.completeGame z plan) Q)≤Journal.averaged fee+n
  unfold Journal.averaged
  rw [CoinFamily.flip ($ᵗ SeedTable) ($ᵗ Table Vertex),CoinFamily.flip ($ᵗ SeedTable) ($ᵗ Table Vertex) fee]
  exact (expectedValue_mono _ one).trans_eq (by rw [expectedValue_add,expectedValue_const])
#print axioms remaining_of_receipt
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
