import ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies
/-! The exposed candidate has no private-address requests outside its explicit
trusted disclosures, including the entire raw verifier and arbitrary adversary. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposureInterface
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityTrustedFamilies (Only)
open ShrincsSecurityDigestGame (Marked)
open ShrincsSecurityExposure (Exposed ExposedProgram game rest promote)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 9000
set_option linter.constructorNameAsVariable false

variable {I α β : Type} {SP : OracleSpec I}
private theorem bind {P : I → Prop} {p : OracleComp SP α} {k : α → OracleComp SP β} (hp : Only P p) (hk : ∀ v, Only P (k v)) : Only P (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simpa using hk _
  | query_bind q k' ih => rw [bind_assoc]; exact ⟨hp.1,fun v => ih v (hp.2 v)⟩
private theorem map {P : I → Prop} {p : OracleComp SP α} (f : α → β) (hp : Only P p) : Only P (f <$> p) := by rw [map_eq_pure_bind]; exact bind hp (fun _ => trivial)

def accessible : Exposed.Domain → Prop | .inl (.inl (.inr (.inr _))) => False | _ => True

private theorem pub {α : Type} (p : OracleComp HashSpec α) : Only accessible (promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.embed p))) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [promote,ShrincsSecurityDigestGame.raw,ShrincsSecurityDigestGame.world,ShrincsPrivateSigning.embed,Only]
  | query_bind q k ih =>
    simp only [promote,ShrincsSecurityDigestGame.raw,ShrincsSecurityDigestGame.world,ShrincsPrivateSigning.embed,simulateQ_bind,liftM_bind]
    exact ⟨trivial,fun ans => ih ans⟩

private theorem forward (q : World.Domain) : Only accessible (ShrincsSecurityExposure.forward q) := by cases q <;> exact ⟨trivial,fun _ => trivial⟩

private theorem signing (m : Message) : Only accessible (ShrincsSecurityExposure.sign m) := by
  exact ⟨trivial,fun _ => ⟨trivial,fun _ => ⟨trivial,fun _ => trivial⟩⟩⟩

private theorem handle (q : (World + SigningSpec ShrincsPrivateGame.sizes).Domain) : Only accessible ((ShrincsSecurityExposure.handlers q).run) := by
  cases q with
  | inl w => simp only [ShrincsSecurityExposure.handlers,QueryImpl.add_apply_inl,QueryImpl.liftTarget,WriterT.run_liftM]; apply map _ (forward w)
  | inr m => simp only [ShrincsSecurityExposure.handlers,ShrincsSecurityExposure.signing,QueryImpl.add_apply_inr,QueryImpl.run_withLogging_apply]; exact bind (map _ (signing m)) (fun _ => trivial)

private theorem interact {α : Type} (a : OracleComp (World + SigningSpec ShrincsPrivateGame.sizes) α) : Only accessible ((simulateQ ShrincsSecurityExposure.handlers a).run) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [Only]
  | query_bind q k ih =>
    rw [simulateQ_query_bind,WriterT.run_bind]
    exact bind (handle q) (fun st => map _ (ih st.1))

theorem candidate (a : Adversary ShrincsPrivateGame.sizes) : Only accessible (game a) := by
  unfold game; apply bind; · exact ⟨trivial,fun _ => trivial⟩
  intro pk
  unfold rest; apply bind (interact (a pk)); rintro ⟨final,log⟩; cases final with
  | none => trivial
  | some forgery => cases forgery; exact bind (pub _) (fun _ => trivial)

theorem cut {α : Type} (p : ExposedProgram α) (c : Exposed.Domain → Nat) (Q : Nat) (h : Only accessible p) : Only accessible (ShrincsQueryCutoff.cut c p Q) := by
  induction p using OracleComp.inductionOn generalizing Q with
  | pure v => trivial
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]; split
    · exact ⟨h.1,fun v => ih v _ (h.2 v)⟩
    · trivial

end ShrincsGolfCandidate.ShrincsSecurityExposureInterface
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureInterface.candidate
