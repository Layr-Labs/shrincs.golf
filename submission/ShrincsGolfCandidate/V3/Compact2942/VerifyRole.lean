import ShrincsGolfCandidate.V3.Compact2942.VerifyPrefixModel
import ShrincsGolfCandidate.V3.Compact2942.VerifyTight2942
import ShrincsGolfCandidate.V3.Compact2942.Tape
import ShrincsGolfCandidate.V3.Compact2942.Ideal

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyRole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon VerifyTight2942 VerifyHt2942
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def model (answer : RvCommon.Tape) (m : Message) (pk : PublicKey) (s : Wire.Short) : VerifyModel2942 :=
  let (raw, n) := VerifyPrefix.recoverOn answer 0 m s
  match raw with
  | none => ⟨false, n, n⟩
  | some w =>
    let v := verifyOn2942 (fun j => answer (n + j)) m pk (Spec.decodeSig w)
    ⟨v.accepted, n + v.calls, n + v.comps⟩

structure Ended (t : MachineState) (ok : Bool) : Prop where
  halt : fetch VerifyImage.image t = some (.base .ECALL)
  service : t.getReg .x5 = 1
  code : t.getReg .x10 = if ok then 0 else 1

private theorem recoverOn_some_mod (ans : RvCommon.Tape) (m : Message) (s : Wire.Short)
    (w : Wire.Long) (n : Nat) (h : VerifyPrefix.recoverOn ans 0 m s = (some w, n)) :
    ∀ l : Fin 4, ((Spec.decodeSig w).ht l).ctr.toNat % wotsDiv l = 0 := by
  unfold VerifyPrefix.recoverOn at h
  dsimp only at h
  by_cases hu : Wire.usable (Wire.compactView s)
  · rw [if_pos hu] at h
    injection h with h1 _
    unfold Wire.restore Wire.restoreWith at h1
    rw [if_pos hu] at h1
    injection h1 with hw
    subst w
    exact Recover.rebuild_ctrs_mod (Wire.compactView s) hu _
  · rw [if_neg hu] at h; cases h

theorem path (pre : VerifyPrefix.Contract) (ans : RvCommon.Tape) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model ans m pk s
    ∃ k c t, k ≤ 161100 ∧ c + 1 ≤ 560400 ∧ v.comps ≤ 2413 ∧
      Trace VerifyImage.image ans 0 (initialState VerifyImage.submission .verify (m, pk, s)) k c v.comps v.calls t ∧
      Ended t v.accepted := by
  obtain ⟨a, d, u, ha, hd, hu, first, post⟩ := pre ans 0 m pk s
  generalize he : VerifyPrefix.recoverOn ans 0 m s = z at hu first post
  rcases z with ⟨r, n⟩
  simp only [model, he]
  cases r with
  | none =>
    obtain ⟨h1, h2, h3⟩ := post
    exact ⟨a, d, u, by omega, by omega, le_trans hu (by decide), first, h1, h2, h3⟩
  | some w =>
    have eq : u = VerifyFirst.afterLui (VerifyInput.loaded m pk w) := post
    subst u
    have hdiv := recoverOn_some_mod ans m s w n he
    obtain ⟨k, c, t, hk, hc, new, closed⟩ := verify_fromLui_2942 (fun j => ans (n + j)) m pk w hdiv
    have after := Tape.shift ans n new
    simp only [Nat.add_zero] at after
    change n ≤ 7 at hu
    have limit := VerifyTight2942.comps (fun j => ans (n + j)) m pk (Spec.decodeSig w)
    refine ⟨k + a, d + c, t, by omega, by omega,
      (show n + (verifyOn2942 (fun j => ans (n + j)) m pk (Spec.decodeSig w)).comps ≤ 2413 by omega),
      first.trans ?_, ⟨closed.ecall, closed.service, closed.code⟩⟩
    simpa only [Nat.zero_add] using after

theorem bounded (pre : VerifyPrefix.Contract) (input : Input VerifyImage.submission.sizes .verify) :
    Spec.AllQueriesBounded (VerifyImage.submission.run .verify input) := by
  rcases input with ⟨m, pk, s⟩
  apply Spec.allQueriesBounded_bind
  · apply allQueriesBounded_of_tapes _ 0
    intro ans
    obtain ⟨k, c, t, hk, _, _, p, e⟩ := path pre ans m pk s
    let fuel := CYCLE_LIMIT - k - 1
    have tot : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
    have tail := execute_halt fuel e.halt e.service
    have last : boundedOn (execute VerifyImage.image (fuel + 1) t) ans
        (0 + (model ans m pk s).calls) = true := by rw [tail]; rfl
    exact tot ▸ p.boundedOn (fuel + 1) last
  · intro _; exact Spec.allQueriesBounded_pure _

theorem evaluated (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model (fun _ => h) m pk s
    let r := VerifyImage.submission.run .verify (m, pk, s)
    (evalWithAnswerFn h r).output = (if v.accepted then some () else none) ∧
    (evalWithAnswerFn h r).cycles ≤ 560400 ∧ (evalWithAnswerFn h r).compressions ≤ 2413 ∧
    Spec.hashCalls h r = v.calls := by
  intro v r
  obtain ⟨k, c, t, hk, hc, hb, p, endState⟩ := path pre (fun _ => h) m pk s
  let fuel := CYCLE_LIMIT - k - 1
  have tot : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have e := p.evaluate (fuel + 1)
  rw [tot, execute_halt fuel endState.halt endState.service] at e
  change evalWithAnswerFn h (execute (VerifyImage.submission.image .verify) CYCLE_LIMIT
      (initialState VerifyImage.submission .verify (m, pk, s))) = _ ∧
    Spec.hashCalls h (execute (VerifyImage.submission.image .verify) CYCLE_LIMIT
      (initialState VerifyImage.submission .verify (m, pk, s))) = _ at e
  unfold r Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind, e.1, e.2, evalWithAnswerFn_pure, Spec.hashCalls_pure, Nat.add_zero]
  change (if (if t.getReg .x10 = 0 then Riscv.Exit.success else .failure) = .success then some () else none) =
      (if v.accepted then some () else none) ∧ _ ∧ _ ∧ _
  constructor
  · rw [endState.code]
    change (if (if (if v.accepted then (0 : Word) else 1) = 0 then Riscv.Exit.success else .failure) = .success then some () else none) = _
    cases v.accepted <;> rfl
  · exact ⟨hc, hb, rfl⟩

theorem model_const (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    let v := model (fun _ => h) m pk s
    (if v.accepted then some () else none) = evalWithAnswerFn h (Ideal.programs .verify (m, pk, s)) ∧
    v.calls = Table.calls h (Ideal.programs .verify (m, pk, s)) := by
  intro v
  rw [Ideal.verify, Ideal.verify_calls]
  have hrel := Recover.expandWithRoot_verifyOn2942 h m pk s
  obtain ⟨out, cost⟩ := VerifyPrefix.constant h 0 m s
  by_cases hu : Wire.usable (Wire.compactView s)
  · rw [if_pos hu] at hrel
    dsimp only at hrel
    have hrec : VerifyPrefix.recoverOn (fun _ => h) 0 m s =
        (some (Wire.longView.symm (Wire.rebuild (Wire.compactView s)
          (evalWithAnswerFn h (ScanFts.scan m (Views.randomizer (Wire.compactView s).lowNodes)
            (8 * (Wire.compactView s).group.toNat) 7 0)))),
         Table.calls h (ScanFts.scan m (Views.randomizer (Wire.compactView s).lowNodes)
            (8 * (Wire.compactView s).group.toNat) 7 0)) := by
      apply Prod.ext
      · rw [out]; unfold ScanFts.expandBase; rw [if_pos hu, evalWithAnswerFn_map]
        unfold Wire.restore Wire.restoreWith Wire.rebuild; rw [if_pos hu]
      · rw [cost]; unfold ScanFts.expandBase; rw [if_pos hu, Table.calls_map]
    unfold v model
    rw [hrec]
    exact ⟨hrel.1.symm, hrel.2.symm⟩
  · rw [if_neg hu] at hrel
    have hrec : VerifyPrefix.recoverOn (fun _ => h) 0 m s = (none, 0) := by
      unfold VerifyPrefix.recoverOn; simp [hu]
    unfold v model
    rw [hrec, hrel.1, hrel.2]
    exact ⟨rfl, rfl⟩

theorem output (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    (evalWithAnswerFn h (VerifyImage.submission.run .verify (m, pk, s))).output =
      evalWithAnswerFn h (Ideal.programs .verify (m, pk, s)) :=
  (evaluated pre h m pk s).1.trans (model_const h m pk s).1

theorem calls (pre : VerifyPrefix.Contract) (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Short) :
    Table.calls h (Ideal.programs .verify (m, pk, s)) ≤
      Table.calls h (VerifyImage.submission.run .verify (m, pk, s)) :=
  le_of_eq (((model_const h m pk s).2.symm).trans (evaluated pre h m pk s).2.2.2.symm)

end ShrincsGolfCandidate.V3.Compact2942.VerifyRole
