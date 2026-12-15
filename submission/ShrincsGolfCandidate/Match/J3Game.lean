import ShrincsGolfCandidate.Match.SpikeJGame
import ShrincsGolfCandidate.S2795.Infra
namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open SpikeJ
open scoped ENNReal

/-- An R97 adversary with a continuation that sees the raw answer of a table call. -/
inductive AdvY (G Msg D Qry : Type) where
  | done
  | hq (r : G) (m : Msg) (k : Option D → AdvY G Msg D Qry)
  | sign (m : Msg) (k : Option (G × D) → AdvY G Msg D Qry)
  | other (k : AdvY G Msg D Qry)
  | call (q : Qry) (hit : BitVec 256 → Bool) (g : ℝ≥0∞) (k : BitVec 256 → AdvY G Msg D Qry)

variable {G Msg D Qry : Type}

def toAdv (t : Qry → BitVec 256) : AdvY G Msg D Qry → Adv G Msg D
  | .done => .done
  | .hq r m k => .hq r m fun a => toAdv t (k a)
  | .sign m k => .sign m fun a => toAdv t (k a)
  | .other k => .other (toAdv t k)
  | .call q _ _ k => .other (toAdv t (k (t q)))

variable [DecidableEq G] [DecidableEq Msg]

/-- Joint node law of a table query. The R97 other step costs the same single step. -/
def callStep (P : Prm G D) (s : St G Msg D) (answer : ProbComp (BitVec 256)) :=
  answer >>= fun y => otherStep P s >>= fun s' => pure (y, s')

/-- The total budget is supplied to SAdv.play. The interpreter enforces the signing budget. -/
noncomputable def tree (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool)
    (answer : Qry → ProbComp (BitVec 256)) : AdvY G Msg D Qry → ℕ → St G Msg D → SAdv
  | .done, _, _ => .done
  | .hq r m k, l, s => .node (hqStep P r m s) (fun p => flag s p.2) 0 fun p =>
      tree P flag answer (k p.1) l p.2
  | .sign _ _, 0, _ => .done
  | .sign m k, l + 1, s => .node (signStep P m s) (fun _ => false) 0 fun p =>
      tree P flag answer (k p.1) l p.2
  | .other k, l, s => .node (otherStep P s) (fun _ => false) 0 fun s' =>
      tree P flag answer k l s'
  | .call q hit g k, l, s => .node (callStep P s (answer q)) (fun p => hit p.1) g fun p =>
      tree P flag answer (k p.1) l p.2

noncomputable abbrev lazyTree (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool) :=
  tree (Qry := Qry) P flag (fun _ => $ᵗ BitVec 256)

theorem lazy_survival (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool)
    (A : AdvY G Msg D Qry) (l n : ℕ) (s : St G Msg D) (gs h : ℝ≥0∞)
    (hgs : gs ≠ ⊤) (hh : h ≠ ⊤) (good : Good gs h (lazyTree P flag A l s)) :
    expectedValue (play (lazyTree P flag A l s) n) J + (1 - h)^n ≤ gs * n + 1 :=
  lemmaS gs h hgs hh _ good n

end ShrincsGolfCandidate.J3
