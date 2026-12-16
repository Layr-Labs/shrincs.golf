-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairGen
/-! `pairKS% q`: the second-moment table up to load `q`, scale `2 ^ 40`, in the layout of `pairKT%`; `SQ` is built from these cells. -/
namespace PairLit
open Lean
def tabKS (q : Nat) : List (List (List Nat)) :=
  let T := (Array.range 3).map (same 2)
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => (List.range (s - x + 1)).map fun y =>
    pack 128 <| (List.range (min s 8 + 1)).flatMap fun i =>
      let a := min s 8 - i
      (List.range 3).map fun d => if a = 8 then mul2 s x y else cell 2 (gt T d) a (s - a) x y
end PairLit
open Lean Elab Term in
elab "pairKS%" q:num : term => return PairLit.lit3 (PairLit.tabKS q.getNat)
