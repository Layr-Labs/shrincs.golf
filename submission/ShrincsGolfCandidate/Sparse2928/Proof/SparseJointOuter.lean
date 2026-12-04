import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTapeOrigin
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLiveForward
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierEvent
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExperiment
namespace ShrincsGolfCandidate.Sparse2928.JointOuter
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore JointSecurity
open JointIdeal
open V3.SecPlanting (Words structuredQueries)
open V3.SecTransfer (extend specGameWithKey)
open scoped ENNReal
set_option maxRecDepth 12000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 530

noncomputable def world {E : Finset Query} (all : structuredQueries⊆E) (sk : SecretKey) (x : JointCost.Tables E) :
    JointCoupling.Tables E := ⟨sk,x.lower,x.upper,WordSecurity.eager E x.ordinary,all⟩

def Bad {E : Finset Query} (s : JointCost.Sample E) : Prop :=
  (((JointCost.keyHit s ∨ s.1.2.2=true) ∨ JointCost.wordHit (fun _=>0) s) ∨ JointCost.bindingHit s) ∨ s.1.2.1.hit=true

private theorem event (E : Finset Query) (all : structuredQueries⊆E) (x : JointCost.Tables E) (sk : SecretKey)
    (a : Adversary Images.sizes) (Q : Nat) (z : JointCost.Both JointCost.GameValue)
    (member : z∈support (JointCost.forTables x a Q))
    (hit : JointVerify.Event (world all sk x) (JointForward.forgetCoverage z)) : Bad ((x,z),sk) := by
  rcases hit with (privateKey|binding|advanced)|word|⟨origins,noCert⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl privateKey)))
  · exact Or.inl (Or.inr binding)
  · exact Or.inl (Or.inl (Or.inl (Or.inr advanced)))
  · exact Or.inl (Or.inl (Or.inr word))
  · apply Or.inr
    cases bad : z.1.hit with
    | true=>rfl
    | false=>exact False.elim (noCert (TapeOrigin.ownCache _ _ _ a Q z member bad origins))

noncomputable def fixed {E : Finset Query} (t : JointCoupling.Tables E) (a : Adversary Images.sizes) :
    ProbComp (Bool × Nat) :=
  ($ᵗ Words E) >>= fun w=>(specGameWithKey (t.complete ∅ w) (entries (t.complete ∅ w)) a t.key).run 0

def Success (Q : Nat) (z : Bool × Nat) : Prop := z.1=true ∧ z.2≤Q

attribute [local irreducible] idealRun PublicKeygen.keygen specGameWithKey proposal

private theorem actual_ideal {E : Finset Query} (t : JointCoupling.Tables E) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[Success Q | fixed t a] = Pr[CutWin Won Q | JointCoupling.eager t ∅ (proposal a (JointVerify.pk t)) 364031 (JointCoupling.initial t (Q-364031)) []] := by
  simp only [fixed,JointCoupling.eager,probEvent_bind_eq_expectedValue]
  apply expectedValue_congr_of_support
  intro w _
  have priced:=ideal_event (t.complete ∅ w) t.key a Q
  have key := publickey_stable t.key t.lower t.upper t.normal (extend E ∅ w)
  rw [show PublicSign.run (t.complete ∅ w) (PublicKeygen.keygen t.key)=JointVerify.pk t from key] at priced
  exact priced

private theorem from_world {E : Finset Query} (x : JointCost.Tables E) (sk : SecretKey) (all : structuredQueries⊆E)
    (a : Adversary Images.sizes) (Q : Nat) (enough : 364031≤Q)
    (cmp : let t:=world all sk x; JointCoupling.Comparison t Q Won (JointVerify.Event t) (proposal a (JointVerify.pk t))) :
    Pr[Success Q | fixed (world all sk x) a] ≤
      Pr[fun z=>Bad ((x,z),sk) | JointCost.forTables x a Q] := by
  let t:=world all sk x
  let s:=JointCoupling.initial t (Q-364031)
  have init:=JointCoupling.links_start t (Q-364031)
  have paid : Q≤364031+s.credit.left := by change Q≤364031+(Q-364031);omega
  have owned:=cmp ∅ SparseAdvance.initial 364031 s [] init paid
  rw [actual_ideal]
  refine owned.trans ?_
  have launch:=JointForward.play_start t.lo t.hi t.normal a Q
  change JointForward.run t.lo t.normal (jointGame a t.hi Q) JointForward.blank =
    JointCoupling.exec t (proposal a (JointVerify.pk t)) s SparseAdvance.initial at launch
  rw [←launch,JointForward.live_event]
  exact probEvent_mono (fun z hz bad=>event E all x sk a Q z hz bad)

noncomputable def selected (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) : ProbComp (JointCost.Sample E) := do
  let sk←$ᵗ SecretKey
  let x←JointCost.sampleTables E
  let z←JointCost.forTables x a Q
  pure ((x,z),sk)

private theorem law (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[JointCost.drawn E a Q]=𝒮[selected E a Q] := by
  unfold JointCost.drawn
  simp only [map_eq_pure_bind]
  rw [evalSPMF_bind_bind_swap]
  unfold selected JointCost.beforeKey
  simp only [bind_assoc,bind_map_left,pure_bind]

attribute [local irreducible] fullSet splitHash hybrid extend entries

private theorem fixed_draw (a : Adversary Images.sizes) (extra : Finset Query)
    (all : structuredQueries⊆fullSet a extra) :
    separatedRun a extra =
      (($ᵗ SecretKey) >>= fun sk=>JointCost.sampleTables (fullSet a extra) >>= fun x=>fixed (world all sk x) a) := by
  unfold separatedRun JointCost.sampleTables
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro sk
  apply bind_congr
  intro uw
  apply bind_congr
  intro lw
  apply bind_congr
  intro normal
  unfold fixed world JointCoupling.Tables.complete JointCoupling.Tables.base WordSecurity.eager
  rfl

private theorem selected_prob (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[Bad | selected E a Q] =
      expectedValue ($ᵗ SecretKey) (fun sk=>expectedValue (JointCost.sampleTables E)
        (fun x=>Pr[fun z=>Bad ((x,z),sk) | JointCost.forTables x a Q])) := by
  unfold selected
  simp only [←map_eq_pure_bind,probEvent_bind_eq_expectedValue,probEvent_map,Function.comp_def]

/-- The per-table comparison hypothesis of `separated`, quantified over the coverage proof.
Stating it as a definition keeps `world` applied to a proof of `structuredQueries ⊆ _` out of the
statement of an exported theorem: when the module is written, Lean's library-suggestion symbol
pass reduces the types of such arguments under a fixed recursion limit, and the concrete
`structuredQueries` set exceeds it (a panic, which aborts the build under `LEAN_ABORT_ON_PANIC`). -/
def Compared (a : Adversary Images.sizes) (extra : Finset Query) (Q : Nat) : Prop :=
  ∀ (all : structuredQueries⊆fullSet a extra) (x : JointCost.Tables (fullSet a extra)) (sk : SecretKey),
    let t:=world all sk x
    JointCoupling.Comparison t Q Won (JointVerify.Event t) (proposal a (JointVerify.pk t))

theorem separated (a : Adversary Images.sizes) (extra : Finset Query) (Q : Nat) (enough : 364031≤Q)
    (all : structuredQueries⊆fullSet a extra) (cmp : Compared a extra Q) :
    Pr[Success Q | separatedRun a extra] ≤ Pr[Bad | JointCost.drawn (fullSet a extra) a Q] := by
  let E:=fullSet a extra
  have drawLaw:=law E a Q
  rw [←probEvent_evalSPMF (p:=Bad),drawLaw,probEvent_evalSPMF,selected_prob,fixed_draw a extra all]
  simp only [probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro sk
  apply expectedValue_mono
  intro x
  exact from_world x sk all a Q enough (cmp all x sk)

end ShrincsGolfCandidate.Sparse2928.JointOuter
#print axioms ShrincsGolfCandidate.Sparse2928.JointOuter.separated
