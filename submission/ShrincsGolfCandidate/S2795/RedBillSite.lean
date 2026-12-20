-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedBillLaw
import ShrincsGolfCandidate.S2795.RedFtsStrike

/-!
# Price of one hash call (`RedBillSite.lean`)

`queryBad`: call `q` with the fresh answer `y` strikes, or guesses a hidden value. Output hits of doubled nodes are not in it: each call there
pays `mRep` to the potential in `RedBillRep.lean` (`repCost`).

`query_price`: whatever has been signed, one call costs at most `cE`, plus `cE / 2` if `HalfBad`, plus `cE` if `RootBad`.
By kind of strike: `price_second`, `price_single`, `price_pair` (hidden), `price_part`, `price_half`, `price_root`.
`queryBad_of_strike`: every strike at a site that is hashed once is such a call.

All numbers are in the section "Numbers".
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Security (HalfBad RootBad cE ofQ)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-! ### Numbers -/

noncomputable def mC : ℝ≥0∞ := fr 1 CHAIN_RADIX + fr 1 (2 ^ 185)
noncomputable def mM (e : Nat) : ℝ≥0∞ := fr 1 (MERKLE_RADIX e) + fr 1 (2 ^ 184)
/-- One call at a doubled node: half the point mass, and the small terms of `RepeatCore`. -/
noncomputable def mRep : ℝ≥0∞ := mM 1 / 2 + fr 1 (2 ^ 184)

/-! ### Values of labels -/

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-! ### A call at a site -/

/-- The hidden inputs of `s` are guessed. -/
def HiddenMatch (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

/-- The call `xs` at `s` guesses the hidden inputs, or its answer hits (sites hashed once). -/
def siteBad (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) (y : BitVec 256) (v : CircuitVals) : Prop :=
  HiddenMatch v sd sw s xs ∨ siteExtra s = 0 ∧ matchesSite v s y

/-! ### Prices by kind -/

open Classical in
/-- Factor on `cE`: 1, and more only after a bad event. -/
noncomputable def surcharge (sd : List GoodDigest) : ℝ≥0∞ := (if HalfBad sd then 1 / 2 else 0) + if RootBad sd then 1 else 0

/-! ### Any call -/

/-- Call `q` with the answer `y` strikes or guesses a secret. `tgt` holds the words that the signer uses, chosen before the secrets are drawn. -/
noncomputable def queryBad (tgt : Words) (sd : List GoodDigest) (sw : Words) (q : Query) (y : BitVec 256) (w : Plant) : Prop :=
  match frame q with
  | some (s, xs) => siteBad sd sw s xs y w.vals
  | none => match repFrame q with
    | some (s, i, x) => ¬ MidDisclosed sd sw s ∧ x = callAns w.vals s i
    | none => match prfAny q with
      | some (k, _) => skSeedOf w.key = k
      | none => match prfMsgFrame q with
        | some (k, _) => skPrfOf w.key = k
        | none => match wotsFrame q with
          | some (f, _, lt, rt) => (sw f = none ∧ (lt, rt) = msgPair w.vals f) ∨
              ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds
          | none => False

end ShrincsGolfCandidate.S2795.Red
