import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFixedWords
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
attribute [local irreducible] live jointGame sampleTables beforeKey

structure View where
  key : SecretKey
  lower : LowerWords
  upper : UpperWords
  normal : Hash
  game : Both GameValue

noncomputable def view {E : Finset Query} (z : Sample E) : View :=
  ⟨z.2,z.1.1.lower,z.1.1.upper,WordSecurity.eager E z.1.1.ordinary,z.1.2⟩

noncomputable def selected (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) : ProbComp View := do
  let sk←$ᵗ SecretKey
  let uw←$ᵗ UpperWords
  let lw←$ᵗ LowerWords
  let z←normalTurn E (jointLow lw uw) (jointHigh lw uw) a Q
  pure ⟨sk,lw,uw,z.1,z.2⟩

theorem sampled_view (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[view <$> drawn E a Q]=𝒮[selected E a Q] := by
  unfold drawn
  simp only [map_bind,Functor.map_map]
  let f (sk : SecretKey) (x : Tables E×Both GameValue):=
    View.mk sk x.1.lower x.1.upper (WordSecurity.eager E x.1.ordinary) x.2
  change 𝒮[beforeKey E a Q >>= fun x=>(fun sk=>f sk x) <$> ($ᵗ SecretKey)]=_
  simp only [map_eq_pure_bind]
  rw [evalSPMF_bind_bind_swap]
  unfold selected beforeKey sampleTables normalTurn
  simp only [bind_assoc,bind_map_left,pure_bind]
  apply evalSPMF_bind_congr';intro sk
  apply evalSPMF_bind_congr';intro uw
  apply evalSPMF_bind_congr';intro lw
  apply evalSPMF_bind_congr';intro nw
  rfl

def viewWord (digest : Hash) (z : View) : Prop :=
  ∃q∈liveCredit z.game,UpperSecurity.WordThreat (hybrid (Frames.seed z.key) z.lower z.upper
    (SparseSignedCache.signedHash (splitHash z.key z.normal digest) z.key z.game.1.state.1)) z.key q

theorem drawn_word (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (digest : Hash)
    (enclosed : wordFootprint a Q⊆E) :
    Pr[wordHit digest | drawn E a Q]≤expectedValue (drawn E a Q)
      (fun z=>(WordSecurity.tag4count (calls z):ENNReal)*risk) := by
  classical
  let fee (z : View):=(WordSecurity.tag4count (liveCredit z.game):ENNReal)*risk
  have dist:=sampled_view E a Q
  have p : Pr[wordHit digest | drawn E a Q]=Pr[viewWord digest | selected E a Q] := by
    rw [←probEvent_evalSPMF (selected E a Q) (viewWord digest),←dist,probEvent_evalSPMF,probEvent_map];rfl
  have e : expectedValue (drawn E a Q) (fun z=>(WordSecurity.tag4count (calls z):ENNReal)*risk)=
      expectedValue (selected E a Q) fee := by
    have eq:=expectedValue_congr (evalSPMF_ext_iff.mp dist) fee
    rwa [expectedValue_map] at eq
  have choose_form : selected E a Q =
      (($ᵗ SecretKey) >>= fun sk=>($ᵗ UpperWords) >>= fun uw=>($ᵗ LowerWords) >>= fun lw=>
        (fun z=>View.mk sk lw uw z.1 z.2) <$> normalTurn E (jointLow lw uw) (jointHigh lw uw) a Q) := by
    simp only [selected,map_eq_pure_bind]
  rw [p,e,choose_form]
  simp only [probEvent_bind_eq_expectedValue,SecCoverage.mean_bind,probEvent_map,expectedValue_map]
  apply expectedValue_mono;intro sk
  apply expectedValue_mono;intro uw
  apply expectedValue_mono;intro lw
  have bound:=normal_word E a Q lw uw sk digest enclosed
  exact bound

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_word
