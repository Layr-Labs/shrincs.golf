-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedProjGame
import ShrincsGolfCandidate.S2795.RedProjHalf
import ShrincsGolfCandidate.S2795.RedFail

/-!
# Lemma 12: the detached game against the digest game (`RedProjMain.lean`)

`PEnv` holds what is drawn before the digest game: secrets, counter tables, the other answers, answers for every digest, coins.
`digest_bill`: covered digests, a price `cE` for every recorded call, and the surcharge for half-known roots cost at most `keyCost`, up to
`2^-366`. `reduction_of`: the theorem `reduction` from lemma 10 (`RealLeDet`) and the bill of lemma 11 (`StruckBill`).
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore ind ind_of ind_of_not probEvent_eq_ev_ind)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO detBadH r97Cost detGame_eq_detGameO)
open scoped ENNReal

set_option exponentiation.threshold 1000

namespace Proj

structure PEnv where
  w : Plant
  raw : CtrTab
  g : Hash
  fib : FibTab
  tp : Tape

/-- The digest game of the key. -/
noncomputable def PEnv.P (e : PEnv) : Prm Salt GoodDigest := decPrm (dK e.w e.raw)
/-- The forger in it. -/
noncomputable def PEnv.A (adv : Adversary Sizes95) (e : PEnv) : Adv Salt Message GoodDigest := player e.w e.raw e.g e.fib e.tp (prog adv e.w) 0 ⟨[], [], []⟩

theorem exists_union {X : Type} [Finite X] (f : X → Finset Query) : ∃ D : Finset Query, ∀ x, f x ⊆ D := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  exact ⟨Finset.univ.biUnion f, fun x => Finset.subset_biUnion_of_mem f (Finset.mem_univ x)⟩

/-! ### The bill -/

end Proj

end ShrincsGolfCandidate.S2795.Security
