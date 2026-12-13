import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.RedPkKFloor

/-!
# Task J6, Deliverable 1: Signing hash-call floor (`J6Floor.lean`)

Every signing query (`signWithFuel fuel sk msg` for any `fuel`, hence `signIdeal sk msg`) starts by
computing the cached version of `htTreeM (skSeedOf sk) 3 0 none []`, the exact same top tree that `keygenIdeal sk`
builds. Therefore every signing call costs at least `Q_KEYGEN = 380,688` raw hash calls for every
hash oracle `h`, by the exact `RedPkKFloor` pattern (`calls_htLeavesM_ge`, `floor_num`).
-/

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)
open ShrincsGolfCandidate.S2795.Transfer

/-- Every `signWithFuel` call (for any `fuel`, secret key `sk`, message `msg`, and oracle `h`)
makes at least `Q_KEYGEN = 380,688` raw hash calls. -/
theorem calls_signWithFuel_ge (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (signWithFuel fuel sk msg) := by
  have he := congrArg (calls h) (Sparse.erase_tree (skSeedOf sk))
  rw [calls_map] at he
  rw [signWithFuel, calls_bind, he, htTreeM, calls_bind]
  exact floor_num.trans
    ((calls_htLeavesM_ge h _ 0).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-- `signIdeal` makes at least `Q_KEYGEN = 380,688` raw hash calls, for every hash oracle `h`. -/
theorem calls_signIdeal_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (signIdeal sk msg) :=
  calls_signWithFuel_ge h M_FTS sk msg

/-- Keygen in `idealProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_keygen_ge (h : Hash) (sk : SecretKey) :
    Q_KEYGEN ≤ calls h (idealProgram .keygen sk) := by
  change Q_KEYGEN ≤ calls h (some <$> keygenIdeal sk)
  rw [calls_map]
  exact calls_keygenIdeal_ge h sk

/-- Signing in `idealProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_sign_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (idealProgram .sign (sk, msg)) :=
  calls_signIdeal_ge h sk msg

end ShrincsGolfCandidate.J6
