-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.Bind

/-! Step equations shared by the fixed-game and projection proofs.
The regular-check bill and reveal proof live in J8.R1. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open ShrincsGolfCandidate.S2795.Red (searchV_some)
open ShrincsGolfCandidate.S2795.Transfer (shared)
open scoped ENNReal

/-! ### Steps of the run -/

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) {α β : Type} (rem srem : Nat) (st : DetSt)

theorem detRun_pure (a : α) : detRun w pm raw (pure a) rem srem st = pure (some (a, rem, srem), st) := rfl
theorem detRun_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      (liftM (World.query (.inl c)) : OracleComp World _) >>= fun x => detRun w pm raw (k x) rem srem st := rfl
theorem detRun_hash_zero (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) 0 srem st =
      pure (none, st) := rfl
theorem detRun_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) srem st =
      detCall w raw st q >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) (srem + 1) st =
      detSign w pm raw st m >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign_stop (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) (h : rem = 0 ∨ srem = 0) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      pure (none, st) := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl
end


theorem addSig_mem (st : DetSt) (x y : Signed) : y ∈ (st.addSig x).sigs ↔ y = x ∨ y ∈ st.sigs := by
  unfold DetSt.addSig
  split_ifs with h
  · exact ⟨.inr, fun a => a.elim (fun e => e ▸ h) id⟩
  · exact List.mem_cons
theorem addSig_rest (st : DetSt) (x : Signed) : (st.addSig x).msgs = st.msgs ∧ (st.addSig x).checks = st.checks := by
  unfold DetSt.addSig; split_ifs <;> exact ⟨rfl, rfl⟩
theorem addSig_checks (st : DetSt) (x : Signed) : (st.addSig x).checks = st.checks := (addSig_rest st x).2

export J8.R1 (decodeHWotsTarget_ok wordsOf_ok skipOk_signed consistent_signed
  signedWords_nil prob_eq_ev mem_rem find_congr)

end ShrincsGolfCandidate.S2769.Red.PkJ
