import ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

def leafAnswer (seed : Node) (lf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let pairs ← KeygenIdeal.seedPairs seed lf 10 0
  let ext ← qQuery (reqPrfWotsExt 3 lf 0 seed)
  let ends ← KeygenIdeal.endpoints lf pairs ext 20 0
  qQuery (reqWotsCompress 20 (by decide) 3 lf 0 ends)

/-- The machine keeps the raw answer in memory as well as returning the
    reduced node in registers. Keygen reads the raw answer at the root. -/
def subtreeAnswer (seed : Node) : Nat → Nat → OracleComp HashSpec (BitVec 256)
  | 0, lf => leafAnswer seed lf
  | k + 1, p => do
    let left ← KeygenIdeal.subtree seed k (2 * p)
    let right ← KeygenIdeal.subtree seed k (2 * p + 1)
    qQuery (reqXmssNode 3 (k + 1) p 0 left right)

theorem subtree_eq (seed : Node) (k p : Nat) :
    KeygenIdeal.subtree seed k p = loNodeM <$> subtreeAnswer seed k p := by
  cases k <;>
    simp only [KeygenIdeal.subtree, KeygenIdeal.leaf, subtreeAnswer, leafAnswer,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

theorem keygen_eq (sk : SecretKey) :
    KeygenIdeal.keygen sk = (fun a => packNode16 (loNode a)) <$> subtreeAnswer (skSeedOf sk) 8 0 := by
  simp only [KeygenIdeal.keygen, subtreeAnswer, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal
