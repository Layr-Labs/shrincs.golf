import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointActualRates

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
open V3.SecPlanting (Words)
set_option maxHeartbeats 310000
set_option maxRecDepth 11500
set_option linter.constructorNameAsVariable false
attribute [local irreducible] live projectedGame jointGame

structure Tables (E : Finset Query) where
  lower : LowerWords
  upper : UpperWords
  ordinary : Words E

noncomputable def sampleTables (E : Finset Query) : ProbComp (Tables E) := do
  let uw←$ᵗ UpperWords
  let lw←$ᵗ LowerWords
  let raw←$ᵗ Words E
  pure ⟨lw,uw,raw⟩

abbrev Sample (E : Finset Query) := (Tables E × Both GameValue) × SecretKey

noncomputable def forTables {E : Finset Query} (t : Tables E) (a : Adversary Images.sizes) (Q : Nat) : ProbComp (Both GameValue) :=
  live (jointLow t.lower t.upper) (jointHigh t.lower t.upper) (WordSecurity.eager E t.ordinary) a Q

noncomputable def beforeKey (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) : ProbComp (Tables E × Both GameValue) :=
  sampleTables E >>= fun t=>(fun z=>(t,z)) <$> forTables t a Q

noncomputable def drawn (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) : ProbComp (Sample E) :=
  beforeKey E a Q >>= fun z=>(fun sk=>(z,sk)) <$> ($ᵗ SecretKey)

def calls {E : Finset Query} (s : Sample E) := liveCredit s.1.2

def keyHit {E : Finset Query} (s : Sample E) : Prop := ∃q∈calls s,UpperSecurity.SecretHit s.2 q

def wordHit {E : Finset Query} (digest : Hash) (s : Sample E) : Prop :=
  let t:=s.1.1
  ∃q∈calls s,UpperSecurity.WordThreat (hybrid (Frames.seed s.2) t.lower t.upper
    (SparseSignedCache.signedHash (splitHash s.2 (WordSecurity.eager E t.ordinary) digest)
      s.2 s.1.2.1.state.1)) s.2 q

def bindingHit {E : Finset Query} (s : Sample E) : Prop := s.1.2.1.value.2.2=true

private theorem mean_drawn {E : Finset Query} (a : Adversary Images.sizes) (Q : Nat)
    (f : Both GameValue→ENNReal) :
    expectedValue (drawn E a Q) (fun s=>f s.1.2)=
    expectedValue (sampleTables E) (fun t=>expectedValue (forTables t a Q) f) := by
  simp only [drawn,beforeKey,SecCoverage.mean_bind,expectedValue_map,Function.comp_def,SecCoverage.mean_const]

theorem drawn_key (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[keyHit | drawn E a Q]≤expectedValue (drawn E a Q) (fun z=>((calls z).map UpperSecurity.privateRate).sum) := by
  have one:=secret_after (beforeKey E a Q) (fun z=>liveCredit z.2)
  apply one.trans_eq
  simp only [drawn,calls,SecCoverage.mean_bind,expectedValue_map,Function.comp_def,SecCoverage.mean_const]

private theorem prob_drawn {E : Finset Query} (a : Adversary Images.sizes) (Q : Nat)
    (f : Both GameValue→Prop) :
    Pr[fun s=>f s.1.2 | drawn E a Q]=
    expectedValue (sampleTables E) (fun t=> Pr[f | forTables t a Q]) := by
  classical
  rw [←SecCoverage.mean_indicator,mean_drawn (E:=E) a Q (fun z=>if f z then (1:ENNReal) else 0)]
  simp only [SecCoverage.mean_indicator]

theorem drawn_trace (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (s : Sample E)
    (hs : s∈support (drawn E a Q)) :
    s.1.2.1.calls.reverse=tag3s (calls s) ∧ (calls s).length≤Q-364031 := by
  simp only [drawn,beforeKey,mem_support_bind_iff,support_map] at hs
  obtain ⟨_,⟨t,_,z,hz,rfl⟩,_,_,rfl⟩:=hs
  exact live_trace (jointLow t.lower t.upper) (jointHigh t.lower t.upper) (WordSecurity.eager E t.ordinary) a Q z hz

theorem drawn_coverage (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[fun s=>s.1.2.1.hit=true | drawn E a Q]≤((Q-364031:Nat):ENNReal)*risk := by
  rw [prob_drawn a Q (fun z=>z.1.hit=true)]
  exact (expectedValue_mono (sampleTables E) (fun (t : Tables E)=>live_coverage (jointLow t.lower t.upper) (jointHigh t.lower t.upper)
    (WordSecurity.eager E t.ordinary) a Q)).trans_eq (SecCoverage.mean_const _ _)

theorem drawn_advance (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[fun s=>s.1.2.2=true | drawn E a Q]≤expectedValue (drawn E a Q) (fun z=>((calls z).map UpperSecurity.advanceRate).sum) := by
  unfold calls
  rw [prob_drawn (E:=E) a Q (fun z=>z.2=true),mean_drawn (E:=E) a Q (fun z=>((liveCredit z).map UpperSecurity.advanceRate).sum)]
  exact expectedValue_mono (sampleTables E) (fun (t : Tables E)=>live_advance (jointLow t.lower t.upper) (jointHigh t.lower t.upper)
    (WordSecurity.eager E t.ordinary) a Q)

attribute [local irreducible] sampleTables forTables beforeKey drawn

theorem drawn_bad (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (enough : 364031≤Q)
    (small : Q<2^127) (digest : Hash)
    (word : Pr[wordHit digest | drawn E a Q]≤expectedValue (drawn E a Q)
      (fun z=>(WordSecurity.tag4count (calls z):ENNReal)*risk))
    (frame : Pr[bindingHit | drawn E a Q]≤expectedValue (drawn E a Q)
      (fun z=>((calls z).map UpperSecurity.circuitRate).sum)) :
    Pr[fun z=>(((keyHit z ∨ z.1.2.2=true) ∨ wordHit digest z) ∨ bindingHit z) ∨ z.1.2.1.hit=true | drawn E a Q]
      ≤(Q:ENNReal)/2^127 :=
  @combine_bad (Sample E) (drawn E a Q) (calls (E:=E)) Q enough small (fun (z : Sample E) (hz : z∈support (drawn E a Q))=>(drawn_trace E a Q z hz).2)
    keyHit (fun z=>z.1.2.2=true) (wordHit digest) bindingHit (fun z=>z.1.2.1.hit=true)
    (drawn_key E a Q) (drawn_advance E a Q) word frame (drawn_coverage E a Q)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_key
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_bad
