import ShrincsGolfCandidate.ShrincsSecurityBlindCoupling
import ShrincsGolfCandidate.ShrincsSecurityBlindProbe
import ShrincsGolfCandidate.ShrincsSecurityExposureRows
/-! The real selective-disclosure handler obeys the signed-row and verifier-step laws along a successful, unflagged execution. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTerminalLaws
open ShrincsGolf OracleSpec OracleComp SLHDSA ShrincsSecurityBlindCoupling
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityBlindExposure (State)
open ShrincsSecurityExposure (Exposed Disclosure)
open ShrincsSecurityBlindFixed (baseHash warm)
open ShrincsSecurityBlindProbe (Inside OK)
open ShrincsSecurityFinalTable (rows root signature values)
open ShrincsSecurityStatePaths (Step)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] ShrincsSecurityBlindExposure.raw ShrincsSecurityDigestPrior.request ShrincsSecurityBlindHandler.fixed

abbrev Core (g hi : Half) (f : Answer) (key : SecretKey) : Step Exposed State := fun q s y t =>
  ShrincsSecurityBlindHandler.Valid g (baseHash f) s.engine ∧ ∃ b, ((y,t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f ((ShrincsSecurityBlindExposure.handle hi key q).run s) s b)

theorem disclosure (g hi : Half) (f : Answer) (key : SecretKey) (d : Disclosure) (s t : State) (y : ShrincsSecurityExposure.HonestSpec.Range d)
    (hit : Core g hi f key (.inr d) s y t) :
    y=evalWithAnswerFn (values g) (ShrincsSecurityWireDisclosure.code d) ∧
    t={s with engine:=ShrincsSecurityReadProgram.finish g s.engine (ShrincsSecurityQueryPath.path (values g) (ShrincsSecurityWireDisclosure.code d))} := by
  obtain ⟨_,b,he⟩ := hit
  change ((y,t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f (ShrincsSecurityBlindExposure.disclose d s) s b) at he
  simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.disclose,simulateQ_bind,StateT.run_bind,ShrincsSecurityReadProgram.fixed,pure_bind,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at he
  exact he.1

private theorem signed_row (g hi : Half) (f : Answer) (key : SecretKey) (m : Message) (r d : BitVec 256) (s t : State) (hit : Core g hi f key (.inl (.inr (root g,m))) s (r,d) t) :
    rows t = ⟨m,r,d⟩::rows s := by
  obtain ⟨_,b,he⟩ := hit; let k := (root g,m)
  change (((r,d),t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f (ShrincsSecurityBlindExposure.row hi k s) s b) at he
  cases hm : s.shadow.table (.inr (.inr m)) with
  | none =>
    cases ht : s.shadow.tape with
    | cons x xs =>
      simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,k,hm,ht,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at he
      rw [he.1.2]; obtain rfl := he.1.1; rfl
    | nil =>
      simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,k,hm,ht,simulateQ_map,StateT.run_map,ShrincsSecurityBlindFixed.blind_coins,support_map] at he
      obtain ⟨_,⟨x,_,rfl⟩,eq⟩ := he; have hh := congrArg (fun z => z.1) eq; cases hh; rfl
  | some v =>
    simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,k,hm,simulateQ_bind,StateT.run_bind,mem_support_bind_iff,simulateQ_pure,StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at he
    obtain ⟨out,one,hh⟩ := he
    let q := ShrincsSecurityDigestPrior.request (root g) m v
    have saved := ShrincsSecurityBlindProbe.records g hi f false q s b out one
    rw [hh.1.1.1,hh.1.1.2,hh.1.2]; change _ :: List.map _ out.1.2.signed = _ :: List.map _ s.signed; rw [saved.1]

theorem row_laws (g hi : Half) (f : Answer) (key : SecretKey) : ShrincsSecurityExposureRows.Laws (Core g hi f key) rows (root g) (signature g) := by
  constructor
  · intro n s y t hit; obtain ⟨_,b,he⟩ := hit
    change ((y,t),(t.engine.seen,false)) ∈ support (ShrincsSecurityBlindFixed.run g f (do let v ← ShrincsSecurityBlindExposure.coin n; pure (v,s)) s b) at he
    simp only [ShrincsSecurityBlindFixed.run,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at he
    obtain ⟨_,_,p⟩ := he; exact congrArg rows p.1.2
  · intro q s y t hit; obtain ⟨_,b,he⟩ := hit
    let s' := {s with keyHit := s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
    exact congrArg (List.map _) (ShrincsSecurityBlindProbe.probes g hi f q s' b ((y,t),(t.engine.seen,false)) he).1
  · intro s y t he; obtain ⟨hv,ht⟩ := disclosure _ _ _ _ _ _ _ _ he; rw [ht]; refine ⟨hv.trans ?_,rfl⟩; exact evalWithAnswerFn_map _ _ _
  · intro s y t he; obtain ⟨hv,ht⟩ := disclosure _ _ _ _ _ _ _ _ he; rw [ht]; exact ⟨hv,rfl⟩
  · intro m s r d t he; exact signed_row _ _ _ _ _ _ _ _ _ he
  · intro r d s y t he; obtain ⟨hv,ht⟩ := disclosure _ _ _ _ _ _ _ _ he; rw [ht]; exact ⟨hv.trans (ShrincsSecurityLabelInterpreter.evaluate _ _ _),rfl⟩
end ShrincsGolfCandidate.ShrincsSecurityBlindTerminalLaws
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTerminalLaws.row_laws
