import ShrincsGolfCandidate.ShrincsSecurityBlindTerminalLaws
import ShrincsGolfCandidate.ShrincsSecurityBlindCoherence
import ShrincsGolfCandidate.ShrincsSecurityGoodPath
/-! Project each unflagged, successful run of the actual blinded oracle onto its good concrete exposure path. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTerminalPath
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindCoupling ShrincsSecurityStatePaths ShrincsSecurityBlindTerminalLaws
open ShrincsSecurityBlindExposure (State initial run charge)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityRowCache (Tape)
open ShrincsSecurityExposure (game Exposed)
open ShrincsSecurityExposureInterface (accessible)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option linter.constructorNameAsVariable false
variable {g hi : Half} {f : Answer} {key : SecretKey}

private theorem project {I α : Type} {sp : OracleSpec I} (T : Step sp State) (p : OracleComp sp α) (s t : BlindState) (y : α)
    (h : Path (fun q a val b => T q a.1 val b.1) p s y t) : Path T p s.1 y t.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | query_bind q k ih => obtain ⟨val,mid,first,last⟩ := h; exact ⟨val,mid.1,first,ih val mid last⟩

private theorem to_core (q : Exposed.Domain) (s t : BlindState) (y : Exposed.Range q) (sok : Coherent g f s) (tok : Coherent g f t) (good : t.2.2=false)
    (hit : (y,t) ∈ support ((full g hi f key q).run s)) : Core g hi f key q s.1 y t.1 := by
  refine ⟨sok.2,s.2.2,?_⟩
  simp only [full,StateT.run,mem_support_bind_iff,mem_support_pure_iff] at hit
  obtain ⟨⟨⟨y',st⟩,seen,b⟩,ho,eq⟩ := hit
  cases eq
  change ((y',st),(st.engine.seen,false)) ∈ support ((simulateQ (ShrincsSecurityBlindHandler.fixed g (ShrincsSecurityBlindFixed.baseHash f)) ((ShrincsSecurityBlindExposure.handle hi key q).run s.1)).run (s.1.engine.seen,s.2.2))
  have so : (s.1.engine.seen,s.2.2)=s.2 := Prod.ext sok.1.symm rfl
  have out : st.engine.seen=seen := tok.1.symm
  have flag : b=false := good
  rw [so,out,←flag]; exact ho

theorem path (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (tape : Tape) (t : State) (gh : ShrincsSecurityBlindHandler.Ghost)
    (hit : ((some true,t),gh) ∈ support ((simulateQ (ShrincsSecurityBlindHandler.fixed g (ShrincsSecurityBlindFixed.baseHash f)) (run hi key (game a) Q (initial tape))).run (fun _ => none,false))) (good : gh.2=false) :
    Path (Core g hi f key) (game a) (initial tape) true t := by
  let s0 : BlindState := (initial tape,fun _ => none,false)
  let fullStep : Step Exposed BlindState := fun q s y t => (y,t) ∈ support ((full g hi f key q).run s)
  have law : (some true,(t,gh)) ∈ support ((simulateQ (full g hi f key) (ShrincsQueryCutoff.cut charge (game a) Q)).run s0) := by
    rw [flatten,support_map]; exact ⟨((some true,t),gh),hit,rfl⟩
  have p := cut fullStep charge (game a) Q s0 (t,gh) true ((support_iff _ _ _ _ _).mp law)
  let stronger : Step Exposed BlindState := fun q s y t => Core g hi f key q s.1 y t.1
  have prev (q s y t) (_ : accessible q) (h : fullStep q s y t) (b : bad s) : bad t := sticky g hi f key q s b (y,t) h
  have next (q s y t) (hq : accessible q) (hs : Coherent g f s) (h : fullStep q s y t) (safe : ¬bad t) : Coherent g f t ∧ stronger q s y t := by
    have hb : t.2.2=false := Bool.eq_false_iff.mpr safe
    have ht := (ShrincsSecurityBlindCoherence.step g hi f key q hq s hs (y,t) h hb).2
    exact ⟨ht,to_core q s t y hs ht hb h⟩
  have start : Coherent g f s0 := ⟨rfl,ShrincsSecurityBlindHandler.initial_valid _ _⟩
  have restricted := ShrincsSecurityGoodPath.restrict fullStep stronger bad (Coherent g f) accessible prev next (game a) (ShrincsSecurityExposureInterface.candidate a) s0 (t,gh) true p start (fun hb => Bool.noConfusion (good.symm.trans hb))
  exact project _ _ _ _ _ restricted.1
end ShrincsGolfCandidate.ShrincsSecurityBlindTerminalPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTerminalPath.path
