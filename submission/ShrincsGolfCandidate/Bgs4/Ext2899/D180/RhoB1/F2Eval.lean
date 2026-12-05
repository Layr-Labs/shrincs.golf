import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Pack

/-!
# RHO-B1 · Fast packed `F2` DFS evaluator (`9L5`, 34 slots)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

def XB8 : Nat := XB ^ 8
def XB9 : Nat := XB ^ 9
def XB10 : Nat := XB ^ 10

def horner10 (x : Nat) : Nat × Nat × Nat × Nat :=
  let h1 := 1
  let h2 := 1 + x * h1
  let h3 := 1 + x * h2
  let h4 := 1 + x * h3
  let h5 := 1 + x * h4
  let h6 := 1 + x * h5
  let h7 := 1 + x * h6
  let h8 := 1 + x * h7
  let h9 := 1 + x * h8
  let h10 := 1 + x * h9
  (h7, h8, h9, h10)

def packF2Vec (pA D : Nat) : Nat :=
  if D == 0 then
    pA * (1 + XB10 * (pA * (1 + XB9 * (pA * (1 + XB8 * pA)))))
  else
    let (h7, h8, h9, h10) := horner10 (D * XB)
    pA * (h10 + XB10 * (pA * (h9 + XB9 * (pA * (h8 + XB8 * (pA * h7))))))

def f2LeafLoop (Am Em D : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, c, q0, acc =>
    let dq := pop (Em &&& pqQ pqLit 5 c)
    if dq == 0 then f2LeafLoop Am Em D n (c + 1) q0 acc
    else
      let Am5 := Am &&& pqP pqLit 5 c
      if Am5 == 0 then f2LeafLoop Am Em D n (c + 1) (q0 + dq) acc
      else
        let qdiff := dq * (2 * q0 + dq)
        f2LeafLoop Am Em D n (c + 1) (q0 + dq) (acc + qdiff * packF2Vec (pop Am5) D)

def f2Leaf (Am Em D : Nat) : Nat × Nat :=
  if Em == 0 || Am == 0 then (0, 0)
  else
    let pQ := pop Em
    let pos := (pQ * pQ) * packF2Vec (pop Am) D
    let q0 := pop (Em &&& pqLE pqLit tbLit.ones 5 0)
    (pos, f2LeafLoop Am Em D 8 1 q0 0)

def wt5 (k : Nat) : Nat :=
  match k with | 0 => 16 | 1 => 8 | 2 => 4 | 3 => 2 | _ => 1

def branchList : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | c + 1 => branchList c ++ [(c + 1, 0), (c + 1, 1)]

def f2Branch (k : Nat) (next : Nat → Nat → Nat → Nat × Nat) (c u Am Em D : Nat) : Nat × Nat :=
  if c == 0 then next Am Em (D + wt5 k * pop Am)
  else
    let Am1 := Am &&& pqP pqLit k c
    let Em1 := Em &&& pqLE pqLit tbLit.ones k (c - u)
    if Am1 == 0 || Em1 == 0 then (0, 0)
    else
      let res := next Am1 Em1 D
      if u == 0 then pairSwap res else res

def f2Step4 (Am Em D : Nat) : Nat × Nat :=
  (branchList 5).foldl (fun acc cu => pairAdd acc (f2Branch 4 f2Leaf cu.1 cu.2 Am Em D)) (0, 0)

def f2Step3 (Am Em D : Nat) : Nat × Nat :=
  (branchList 6).foldl (fun acc cu => pairAdd acc (f2Branch 3 f2Step4 cu.1 cu.2 Am Em D)) (0, 0)

def f2Step2 (Am Em D : Nat) : Nat × Nat :=
  (branchList 7).foldl (fun acc cu => pairAdd acc (f2Branch 2 f2Step3 cu.1 cu.2 Am Em D)) (0, 0)

def f2Step1 (Am Em D : Nat) : Nat × Nat :=
  (branchList 6).foldl (fun acc cu => pairAdd acc (f2Branch 1 f2Step2 cu.1 cu.2 Am Em D)) (0, 0)

def f2Step0 (Am Em D : Nat) : Nat × Nat :=
  (branchList 5).foldl (fun acc cu => pairAdd acc (f2Branch 0 f2Step1 cu.1 cu.2 Am Em D)) (0, 0)

def f2EvalLvl2 (item : (Nat × Nat) × (Nat × Nat)) : Nat × Nat :=
  f2Branch 0 (fun Am1 Em1 D1 => f2Branch 1 f2Step2 item.2.1 item.2.2 Am1 Em1 D1)
    item.1.1 item.1.2 tbLit.ones tbLit.ones 0

def f2EvalList (ls : List ((Nat × Nat) × (Nat × Nat))) : Nat × Nat :=
  ls.foldl (fun acc item => pairAdd acc (f2EvalLvl2 item)) (0, 0)

def f2Lvl2All : List ((Nat × Nat) × (Nat × Nat)) :=
  (branchList 5).flatMap fun b0 => (branchList 6).map fun b1 => (b0, b1)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
