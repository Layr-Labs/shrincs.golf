import ShrincsGolfCandidate.Bgs4.WidthWire
import ShrincsGolfCandidate.Bgs4.WidthFlags
import ShrincsGolfCandidate.Bgs4.WidthBudget.ProjectedMoment

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Wire Codebook Scheme
open WidthWire (Short Long)
open scoped ENNReal
open private zSign from ShrincsGolfCandidate.Bgs4.Budgets

/-- Long signing accumulator paired with the flags learned at the existing hash calls. -/
abbrev Acc := WidthBudget.Store × List Bool

def signPlan : WidthBudget.Plan Acc Short where
  decode := WidthBook.decode
  tree := WidthBudget.rawPlan.tree
  forest := fun sk gd => do
    let (root, raw) ← WidthBudget.rawPlan.forest sk gd
    pure (root, raw, WidthFlags.forest gd)
  add := fun a l ctr cw chains auth =>
    (WidthBudget.rawPlan.add a.1 l ctr cw chains auth, a.2 ++ WidthFlags.ht l cw)
  finish := fun r ctr gd a => do
    let raw ← WidthBudget.rawPlan.finish r ctr gd a.1
    WidthWire.pack a.2 raw

def sign := WidthBudget.sign signPlan

theorem cost : WidthBudget.CostLaws signPlan where
  loss := WidthBudget.rawCost.loss
  valid := WidthBudget.rawCost.valid
  forestCost h sk gd := by
    simp only [signPlan,compBlocks_bind,compBlocks_pure,Nat.add_zero]
    exact WidthBudget.rawCost.forestCost h sk gd
  forestTags sk gd := Budgets.onlyQueries_bind (WidthBudget.rawCost.forestTags sk gd)
    (fun _ => Budgets.onlyQueries_pure _ _)
  treeCost := WidthBudget.rawCost.treeCost
  treeTags := WidthBudget.rawCost.treeTags

theorem sign_moment (sk : SecretKey) (msg : Message) :
    Budgets.V zSign (sign (sk,msg)) ∅ ≤ (2:ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  WidthBudget.sign_moment signPlan cost sk msg

/-- Scalar public wire projection at the instant that a prefix of the flags is known.
    Positions beyond the decoded prefix receive zero high bits; the verifier only
    reads forest or upper-tree openings whose flags are already known. -/
def parsed (m : List Bool) (s : Short) : ParsedSig :=
  let w := WidthWire.expand m s
  (decodeSig w).get (by rfl)

@[simp] theorem decode_parsed (m : List Bool) (s : Short) :
    decodeSig (WidthWire.expand m s) = some (parsed m s) := rfl

def scanHt (s : Short) : Nat → Nat → Node → List Bool → OracleComp HashSpec (Option (Node × List Bool))
  | 0, _, root, flags => pure (some (root,flags))
  | rem+1, pos, input, flags => do
    let l := D_LAYERS-(rem+1)
    let j : Fin D_LAYERS := ⟨l,by dsimp [l];unfold D_LAYERS;omega⟩
    let tr := pos/2^htHeight l
    let lf := pos%2^htHeight l
    let c := ((parsed [] s).ctrsHt j).toNat
    let raw ← hQuery (wireHWots l tr lf c input)
    match WidthBook.decode l raw with
    | none => pure none
    | some cw =>
      let extended := flags ++ WidthFlags.ht l cw
      let ns := (parsed extended s).nodes
      let base := htSigBase l
      let root ← WidthProjected.run (verifyTreeM l tr lf (htHeight l) (htVf cw)
        (sliceNodes ns base (htL l)) (sliceNodes ns (base+htL l) (htHeight l)))
      scanHt s rem tr root extended

/-- One verifier traversal yields both the candidate root and the actual long wire. -/
def replay (msg : Message) (s : Short) : OracleComp HashSpec (Option (Node × Long)) := do
  if WidthCounter.rankField (WidthWire.short s).2.2 ≥ 1820 then return none
  let p := parsed [] s
  let raw ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
  match decodeHMsg raw with
  | none => pure none
  | some gd =>
    let fs := WidthFlags.forest gd
    let root ← WidthProjected.run (bgsVerifyFtsM gd (parsed fs s).nodes)
    let r ← scanHt s D_LAYERS gd.pos.toNat root fs
    pure (do
      let (top, flags) ← r
      let w ← WidthWire.unpack flags s
      pure (top,w))

def verify (i : Message × PublicKey × Short) : OracleComp HashSpec (Option Unit) := do
  let r ← replay i.1 i.2.2
  pure (do
    let (top,_) ← r
    if nodeLo top = i.2.1 then some () else none)

def programs : (k : Program) → Input ⟨2989⟩ k → OracleComp HashSpec (Option (Output ⟨2989⟩ k))
  | .keygen, sk => WidthProjected.keygen sk
  | .sign, i => sign i
  | .verify, i => verify i

end ShrincsGolfCandidate.Bgs4.WidthPublic
