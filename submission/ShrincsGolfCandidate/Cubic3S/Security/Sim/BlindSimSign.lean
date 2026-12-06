import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Security.Sim.Trim

/-!
# Cubic3S Track S3: Sign-Program Interface (`Sim/BlindSimSign.lean`)

Port of `Bgs4/Ext2899/BlindSim2899Sign.lean` onto `Cubic3S`:
- `SignProg`, `signPlain := signIdealPlain`, `progWith`, `progWith_signIdeal`.
- `SignIface sgn` (`val_sound`, `trace_sub` via `Scheme.queryTrace`, `calls_pos`).
- `signIface_plain` and `signIface_memo` (for the RV64IM memoized+capped `Scheme.signIdeal`).
- `real_le_trimmed_with` (1-line wrapper over `Trim.real_le_trimmed_of_signPos`) and `real_le_trimmed`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.BudgetsInfra (evalWithAnswerFn_hQuery)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. The Plain Program & `SignIface` -/

/-- A sign program of the `Cubic3S` (`S = 2,851 B`) scheme. -/
abbrev SignProg : Type := SecretKey × Message → OracleComp HashSpec (Option (Bytes S_BYTES))

/-- The unmemoized uncapped reference signer (`Scheme.signIdealPlain`). -/
abbrev signPlain : SignProg := signIdealPlain

/-- Ideal programs with sign program `sgn` (`keygenIdeal` and `verifyIdeal` are fixed). -/
def progWith (sgn : SignProg) : Programs cubicSizes
  | .keygen, sk => keygenIdeal sk
  | .sign, input => sgn input
  | .verify, input => verifyIdeal input

theorem progWith_signIdeal : progWith signIdeal = idealProgram := by
  funext p input; cases p <;> rfl

@[simp] theorem progWith_sign (sgn : SignProg) (x : SecretKey × Message) :
    progWith sgn .sign x = sgn x := rfl
@[simp] theorem progWith_keygen (sgn : SignProg) (sk : SecretKey) :
    progWith sgn .keygen sk = keygenIdeal sk := rfl
@[simp] theorem progWith_verify (sgn : SignProg) (x : Message × PublicKey × Bytes S_BYTES) :
    progWith sgn .verify x = verifyIdeal x := rfl

/-- The sign-program interface consumed by `BlindSimA..C` and `CapReduce`:
    (a) every accepted output matches `signPlain`,
    (b) query trace is a sublist of `signPlain`'s query trace,
    (c) at least one hash call (`PRF_msg`). -/
structure SignIface (sgn : SignProg) : Prop where
  val_sound : ∀ (h : Hash) (x : SecretKey × Message) (sig : Bytes S_BYTES),
    evalWithAnswerFn h (sgn x) = some sig → evalWithAnswerFn h (signPlain x) = some sig
  trace_sub : ∀ (h : Hash) (x : SecretKey × Message),
    (queryTrace h (sgn x)).Sublist (queryTrace h (signPlain x))
  calls_pos : ∀ (h : Hash) (x : SecretKey × Message), 1 ≤ calls h (sgn x)

/-- The plain reference signer satisfies `SignIface`. -/
theorem signIface_plain : SignIface signPlain where
  val_sound _ _ _ hs := hs
  trace_sub _ _ := List.Sublist.refl _
  calls_pos h x := by
    rcases x with ⟨sk, msg⟩
    have hk : ∃ k, signPlain (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := hk
    rw [hk, calls_bind, calls_hQuery]
    exact Nat.le_add_right 1 _

/-! ### 2. `Scheme.signIdeal` (All-Layer `BAD_LIST` Memo + `REJ_CAP = 11`) Meets `SignIface` -/

theorem queryTrace_signIdeal_sublist (h : Hash) (x : SecretKey × Message) :
    (queryTrace h (signIdeal x)).Sublist (queryTrace h (signPlain x)) := by
  rcases x with ⟨sk, msg⟩
  have h1 : signIdeal (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun prfAns =>
      signTryLoopMemo (skSeedOf sk) (rOfAns prfAns) msg M_FTS 0 [] 0 >>= fun found =>
      pure (Option.map packSignRes found) := rfl
  have h2 : signPlain (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun prfAns =>
      signTryLoopPlain (skSeedOf sk) (rOfAns prfAns) msg M_FTS 0 >>= fun found =>
      pure (Option.map packSignRes found) := rfl
  rw [h1, h2]
  simp only [queryTrace_bind, queryTrace_hQuery, queryTrace_pure, evalWithAnswerFn_hQuery,
    List.singleton_append, List.append_nil]
  refine List.Sublist.cons_cons _ ?_
  have hm := badSound_nil h (skSeedOf sk)
  exact queryTrace_signTryLoopMemo_sublist h (skSeedOf sk)
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 [] 0 hm

theorem calls_signIdeal_pos (h : Hash) (x : SecretKey × Message) : 1 ≤ calls h (signIdeal x) := by
  rcases x with ⟨sk, msg⟩
  have hk : ∃ k, signIdeal (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk, calls_bind, calls_hQuery]
  exact Nat.le_add_right 1 _

/-- The memoized+capped ideal signer `Scheme.signIdeal` satisfies `SignIface`. -/
theorem signIface_memo : SignIface signIdeal where
  val_sound h x sig hs := evalWithAnswerFn_signIdeal_some h x sig hs
  trace_sub := queryTrace_signIdeal_sublist
  calls_pos := calls_signIdeal_pos

/-! ### 3. Trimming for Any `SignIface` Signer (via `Trim.real_le_trimmed_of_signPos`) -/

theorem real_le_trimmed_with (sgn : SignProg) (hI : SignIface sgn) (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] :=
  real_le_trimmed_of_signPos (progWith sgn) (fun h sk msg => hI.calls_pos h (sk, msg)) adv Q

theorem real_le_trimmed (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := by
  rw [← progWith_signIdeal]
  exact real_le_trimmed_with signIdeal signIface_memo adv Q

end ShrincsGolfCandidate.Cubic3S.Security.Sim
