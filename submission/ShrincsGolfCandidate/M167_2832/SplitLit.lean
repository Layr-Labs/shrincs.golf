import Lean.Elab.Term
import ShrincsGolfCandidate.M167_2832.SplitLocalProg

/-!
# Heavy-path split: the bucket law as literals (`SplitLit.lean`)

The kernel needs up to 5 GiB for one run of `KtabF`. So the sums per flag (`AL`) and the two tables (`KL`) are literals,
and `SplitTab*.lean` checks them in slices. `splitA%` and `splitK%` compute the literals natively while this file is
elaborated (they would fill 100 MB of source). They only propose values: nothing is trusted, the kernel checks every entry.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

namespace Native
open Lean
set_option exponentiation.threshold 100000

/-- Table, dimensions and `log2` of the number of ranks. -/
def prm (is0 : Bool) : A4 × ℕ × ℕ × ℕ × ℕ × ℕ := if is0 then (TT0, 7, 9, 10, 10, 9) else (TTM, 7, 8, 8, 5, 11)

/-- Sums `[v][o]` for each flag: excess of the even corners, then of the odd corners. -/
def sums (is0 : Bool) : List (List (List ℕ)) × List (List (List ℕ)) := Id.run do
  let (TT, n0, n1, n2, n3, lg) := prm is0
  let T := (TT.map fun x => (x.map fun y => (y.map List.toArray).toArray).toArray).toArray
  let t := fun a b c d => (((T.getD a #[]).getD b #[]).getD c #[]).getD d 0
  let X := (Array.range (2 ^ lg + 1)).map fun x =>
    if x = 0 then 0 else x * 2 ^ (320 * (220 - Nat.log2 ((2 ^ lg) ^ 20 / x ^ 20)))
  let mut P := Array.replicate 16 (Array.replicate 49 0)
  let mut N := Array.replicate 16 (Array.replicate 49 0)
  for a in [0:n0+1] do
    for b in [0:n1+1] do
      for c in [0:n2+1] do
        for d in [0:n3+1] do
          let mut p := 0
          let mut n := 0
          for i in [0:16] do
            let g := X.getD (t (a + i / 8) (b + i / 4 % 2) (c + i / 2 % 2) (d + i % 2)) 0
            if (i / 8 + i / 4 + i / 2 + i) % 2 = 0 then p := p + g else n := n + g
          if p ≠ n then
            let e := if a = n0 then 8 * t n0 n1 n2 n3 else 0
            let e := e + if b = n1 then 4 * t a n1 n2 n3 else 0
            let e := e + if c = n2 then 2 * t a b n2 n3 else 0
            let e := e + if d = n3 then t a b c n3 else 0
            let s := (if a = n0 then 8 else 0) + (if b = n1 then 4 else 0) + (if c = n2 then 2 else 0) + if d = n3 then 1 else 0
            for v in [0:7] do
              for o in [0:7-v] do
                let w := t a b c d ^ v * e ^ o
                if w ≠ 0 then
                  if n < p then P := P.modify s fun r => r.modify (7 * v + o) (· + (p - n) * w)
                  else N := N.modify s fun r => r.modify (7 * v + o) (· + (n - p) * w)
  let out := fun (A : Array (Array ℕ)) => A.toList.map fun r =>
    (List.range 7).map fun v => (List.range (7 - v)).map fun o => r.getD (7 * v + o) 0
  return (out P, out N)

/-- The table from the sums. -/
def table (is0 : Bool) : List (List (List ℕ)) :=
  let (P, N) := sums is0
  let lg := if is0 then 9 else 11
  let g3 := fun (l : List (List (List ℕ))) i j k => ((l.getD i []).getD j []).getD k 0
  let cell := fun (A : List (List (List ℕ))) => (List.range 21).map fun u => (List.range 7).map fun v =>
    (List.range (7 - v)).map fun o => (List.range 16).foldl (fun s i => s + (M15.getD u []).getD i 0 * g3 A i v o) 0
  let CP := cell P
  let CN := cell N
  let ke := fun C z m j => (List.range (min j m + 1)).foldl (fun s v =>
    s + (pas.getD m []).getD v 0 * (pas.getD (z - m) []).getD (j - v) 0 * g3 C (z - m - (j - v)) v (m - v)) 0
  (List.range 21).map fun z => (List.range (min z 6 + 1)).map fun m => (List.range (z + 1)).map fun j =>
    (ke CP z m j - ke CN z m j) * 2 ^ (77 - lg * (m + 1))

def lst (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty)
/-- `x` as `lo + 2 ^ k * hi` with parts below `2 ^ 8800`: printing a literal for the contest's export takes quadratic time. -/
def num : ℕ → ℕ → Expr
  | 0, x => mkRawNatLit x
  | i + 1, x =>
    let k := 8800 * 2 ^ i
    if x < 2 ^ k then num i x else
      mkApp2 (mkConst ``Nat.add) (num i (x % 2 ^ k))
        (mkApp2 (mkConst ``Nat.mul) (mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit k)) (num i (x / 2 ^ k)))
def lit3 (l : List (List (List ℕ))) : Expr :=
  let n := mkConst ``Nat
  let L := mkApp (mkConst ``List [0])
  lst (L (L n)) (l.map fun x => lst (L n) (x.map fun y => lst n (y.map (num 3))))

end Native

open Lean Elab Term in
/-- `splitA% is0 sign`: sums of one sign for the 16 flags. -/
elab "splitA%" z:num s:num : term => do
  let r := Native.sums (z.getNat == 0)
  return Native.lit3 (if s.getNat == 0 then r.1 else r.2)
open Lean Elab Term in
/-- `splitK% r`: the table of round 0, or of the middle rounds. -/
elab "splitK%" z:num : term => return Native.lit3 (Native.table (z.getNat == 0))

end ShrincsGolfCandidate.M167_2832.SplitLocal
