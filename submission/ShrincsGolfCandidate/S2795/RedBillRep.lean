-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedBillSite
import ShrincsGolfCandidate.M167_2832.RepeatCore

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.M167_2832
open scoped ENNReal

abbrev Check : Type := List GoodDigest × Words × Query × BitVec 256

noncomputable def repFirstStep (ch : Check) : Option (Site × BitVec 256) :=
  match frame ch.2.2.1 with
  | some (s, _) => if siteExtra s = 0 then none else some (s, ch.2.2.2)
  | none => none

noncomputable def repMidStep (ch : Check) : Option (Site × Nat × BitVec 256 × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none => (repFrame ch.2.2.1).map fun p => (p.1, p.2.1, p.2.2, ch.2.2.2)

noncomputable def repFirstOf (checks : List Check) : List (Site × BitVec 256) := checks.filterMap repFirstStep
noncomputable def repMidOf (checks : List Check) : List (Site × Nat × BitVec 256 × BitVec 256) := checks.filterMap repMidStep

def repLookup (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) (i : Nat) (x : BitVec 256) :
    Option (BitVec 256) :=
  (repMid.find? fun e => decide (e.1 = s ∧ e.2.1 = i ∧ e.2.2.1 = x)).map fun e => e.2.2.2

def midOf (v : CircuitVals) (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) :
    RepeatCore.Mid (BitVec 256) := fun r x =>
  if r < siteExtra s then
    if x = callAns v s (siteExtra s - 1 - r) then some (callAns v s (siteExtra s - 1 - r + 1))
    else repLookup repMid s (siteExtra s - 1 - r) x
  else none

def RepWin (v : CircuitVals) (repFirst : List (Site × BitVec 256))
    (repMid : List (Site × Nat × BitVec 256 × BitVec 256)) (s : Site) : Prop :=
  ∃ y, (s, y) ∈ repFirst ∧
    ∃ z, RepeatCore.endOf (midOf v repMid s) (siteExtra s) y = (0, z) ∧ siteRed s z = siteRed s (v.av s)

end ShrincsGolfCandidate.S2795.Red
