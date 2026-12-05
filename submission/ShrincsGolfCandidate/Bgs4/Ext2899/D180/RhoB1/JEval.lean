import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBase

/-!
# RHO-B1 · Fast packed `J` DFS evaluator (`9L5`, `46` slots across `d = 0..4`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

def J_XB9 : Nat := XB ^ 9
def J_XB17 : Nat := XB ^ 17
def J_XB25 : Nat := XB ^ 25
def J_XB32 : Nat := XB ^ 32
def J_XB39 : Nat := XB ^ 39

def horner9 (x : Nat) : Nat × Nat × Nat :=
  let h1 := 1 + x
  let h2 := 1 + x * h1
  let h3 := 1 + x * h2
  let h4 := 1 + x * h3
  let h5 := 1 + x * h4
  let h6 := 1 + x * h5
  let h7 := 1 + x * h6
  let h8 := 1 + x * h7
  (h6, h7, h8)

def packHVec (a F : Nat) : Nat :=
  let (s7, s8, s9) := if F == 0 then (1, 1, 1) else horner9 (F * XB)
  let a2 := a * a
  let a3 := a2 * a
  a * s9 + J_XB9 * (a2 * s8) + J_XB17 * (a3 * s7)

def hLeafNeg (Am Em F : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, c, acc =>
    let Am5 := Am &&& pqP pqLit 5 c
    if Am5 == 0 then hLeafNeg Am Em F n (c + 1) acc
    else
      let Em5 := Em &&& pqQ pqLit 5 c
      if Em5 == 0 then hLeafNeg Am Em F n (c + 1) acc
      else hLeafNeg Am Em F n (c + 1) (acc + pop Em5 * packHVec (pop Am5) F)

def hLeaf (Am Em F : Nat) : Nat × Nat :=
  if Am == 0 || Em == 0 then (0, 0)
  else (pop Em * packHVec (pop Am) F, hLeafNeg Am Em F 8 1 0)

def hBranch (k : Nat) (next : Nat → Nat → Nat → Nat × Nat) (Am Em F : Nat) : Nat × Nat :=
  if Am == 0 || Em == 0 then (0, 0)
  else
    let acc0 := next Am Em (F + wt5 k * pop Am)
    (List.range' 1 (bgsCap k)).foldl (fun acc c =>
      let Am1 := Am &&& pqP pqLit k c
      let Em1 := Em &&& pqQ pqLit k c
      if Am1 == 0 || Em1 == 0 then acc
      else pairAdd acc (pairSwap (next Am1 Em1 F))) acc0

def hStep4 (Am Em F : Nat) : Nat × Nat := hBranch 4 hLeaf Am Em F
def hStep3 (Am Em F : Nat) : Nat × Nat := hBranch 3 hStep4 Am Em F
def hStep2 (Am Em F : Nat) : Nat × Nat := hBranch 2 hStep3 Am Em F
def hStep1 (Am Em F : Nat) : Nat × Nat := hBranch 1 hStep2 Am Em F

def convRow (u1 u2 : List (Nat × Nat)) (k : Nat) : Nat × Nat :=
  (List.range (k + 1)).foldl (fun acc k1 =>
    pairAdd acc (psmul (combT k k1) (pmul (u1.getD k1 (0, 0)) (u2.getD (k - k1) (0, 0))))) (0, 0)

def rjPowers (Rj : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, cur => cur :: rjPowers Rj n (cur * Rj)

def evalBlock (rjPow : List Nat) (cs : List (Nat × Nat)) (rMax : Nat) : Nat × Nat :=
  let t := (List.range (rMax + 1)).foldl (fun (acc : Nat × Nat × Nat) rt =>
    let row := (List.range (rt + 1)).foldl (fun a k =>
      pairAdd a (psmul (combT rt k * rjPow.getD (rt - k) 0) (cs.getD k (0, 0)))) (0, 0)
    (acc.1 + acc.2.2 * row.1, acc.2.1 + acc.2.2 * row.2, acc.2.2 * XB)) (0, 0, 1)
  (t.1, t.2.1)

def combineJ46 (Rj : Nat) (h : Nat × Nat) : Nat × Nat :=
  if h.1 == 0 && h.2 == 0 then (0, 0)
  else
    let u := unpkPairs 24 h
    let u1 := u.take 9
    let u2 := (u.drop 9).take 8
    let u3 := u.drop 17
    let c11 := (List.range 9).map (convRow u1 u1)
    let c12 := (List.range 8).map (convRow u1 u2)
    let c13 := (List.range 7).map (convRow u1 u3)
    let c22 := (List.range 7).map (convRow u2 u2)
    let rjp := if Rj == 0 then [1, 0, 0, 0, 0, 0, 0, 0, 0] else rjPowers Rj 9 1
    let b11 := evalBlock rjp c11 8
    let b12 := evalBlock rjp c12 7
    let b13 := evalBlock rjp c13 6
    let b22 := evalBlock rjp c22 6
    (b11.1 + J_XB9 * b12.1 + J_XB17 * b12.1 + J_XB25 * b13.1 + J_XB32 * b22.1 + J_XB39 * b13.1,
     b11.2 + J_XB9 * b12.2 + J_XB17 * b12.2 + J_XB25 * b13.2 + J_XB32 * b22.2 + J_XB39 * b13.2)

def jLowBranch (k : Nat) (next : Nat → Nat → Nat → Nat × Nat) (c u Am Em Rj : Nat) : Nat × Nat :=
  if c == 0 then next Am Em (Rj + wt5 k * pop Am)
  else
    let Am1 := Am &&& pqP pqLit k c
    let Em1 := Em &&& pqLE pqLit tbLit.ones k (c - u)
    if Am1 == 0 || Em1 == 0 then (0, 0)
    else
      let res := next Am1 Em1 Rj
      if u == 0 then pairSwap res else res

def j0Run : Nat × Nat :=
  combineJ46 0 (hStep1 tbLit.ones tbLit.ones 0)

def j1EvalItem (b0 : Nat × Nat) : Nat × Nat :=
  jLowBranch 0 (fun Am1 Em1 Rj1 => combineJ46 Rj1 (hStep2 Am1 Em1 0))
    b0.1 b0.2 tbLit.ones tbLit.ones 0

def j1EvalList (ls : List (Nat × Nat)) : Nat × Nat :=
  ls.foldl (fun acc it => pairAdd acc (j1EvalItem it)) (0, 0)

def j1All : List (Nat × Nat) := branchList 5

def j2EvalLvl2 (item : (Nat × Nat) × (Nat × Nat)) : Nat × Nat :=
  jLowBranch 0 (fun Am1 Em1 Rj1 =>
    jLowBranch 1 (fun Am2 Em2 Rj2 => combineJ46 Rj2 (hStep3 Am2 Em2 0))
      item.2.1 item.2.2 Am1 Em1 Rj1)
    item.1.1 item.1.2 tbLit.ones tbLit.ones 0

def j2EvalList (ls : List ((Nat × Nat) × (Nat × Nat))) : Nat × Nat :=
  ls.foldl (fun acc it => pairAdd acc (j2EvalLvl2 it)) (0, 0)

def j3EvalLvl2 (item : (Nat × Nat) × (Nat × Nat)) : Nat × Nat :=
  jLowBranch 0 (fun Am1 Em1 Rj1 =>
    jLowBranch 1 (fun Am2 Em2 Rj2 =>
      (branchList 7).foldl (fun acc b2 =>
        pairAdd acc (jLowBranch 2 (fun Am3 Em3 Rj3 => combineJ46 Rj3 (hStep4 Am3 Em3 0))
          b2.1 b2.2 Am2 Em2 Rj2)) (0, 0))
      item.2.1 item.2.2 Am1 Em1 Rj1)
    item.1.1 item.1.2 tbLit.ones tbLit.ones 0

def j3EvalList (ls : List ((Nat × Nat) × (Nat × Nat))) : Nat × Nat :=
  ls.foldl (fun acc it => pairAdd acc (j3EvalLvl2 it)) (0, 0)

def j4LeafNeg (Am Em : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, n1, n2, n3 => (n1, n2, n3)
  | n + 1, c, n1, n2, n3 =>
    let Am5 := Am &&& pqP pqLit 5 c
    if Am5 == 0 then j4LeafNeg Am Em n (c + 1) n1 n2 n3
    else
      let Em5 := Em &&& pqQ pqLit 5 c
      if Em5 == 0 then j4LeafNeg Am Em n (c + 1) n1 n2 n3
      else
        let em5 := pop Em5
        let a5 := pop Am5
        let a52 := a5 * a5
        let a53 := a52 * a5
        j4LeafNeg Am Em n (c + 1) (n1 + em5 * a5) (n2 + em5 * a52) (n3 + em5 * a53)

def j4Leaf (Am Em Rj : Nat) : Nat × Nat :=
  if Am == 0 || Em == 0 then (0, 0)
  else
    let em := pop Em
    let a0 := pop Am
    let a02 := a0 * a0
    let a03 := a02 * a0
    let p1 := em * a0
    let p2 := em * a02
    let p3 := em * a03
    let (n1, n2, n3) := j4LeafNeg Am Em 8 1 0 0 0
    let z11 := pmul (p1, n1) (p1, n1)
    let z12 := pmul (p1, n1) (p2, n2)
    let z13 := pmul (p1, n1) (p3, n3)
    let z22 := pmul (p2, n2) (p2, n2)
    let (s7, s8, s9) := if Rj == 0 then (1, 1, 1) else horner9 (Rj * XB)
    (z11.1 * s9 + J_XB9 * (z12.1 * s8) + J_XB17 * (z12.1 * s8) +
      J_XB25 * (z13.1 * s7) + J_XB32 * (z22.1 * s7) + J_XB39 * (z13.1 * s7),
     z11.2 * s9 + J_XB9 * (z12.2 * s8) + J_XB17 * (z12.2 * s8) +
      J_XB25 * (z13.2 * s7) + J_XB32 * (z22.2 * s7) + J_XB39 * (z13.2 * s7))

def j4EvalLvl2 (item : (Nat × Nat) × (Nat × Nat)) : Nat × Nat :=
  jLowBranch 0 (fun Am1 Em1 Rj1 =>
    jLowBranch 1 (fun Am2 Em2 Rj2 =>
      (branchList 7).foldl (fun acc b2 =>
        pairAdd acc (jLowBranch 2 (fun Am3 Em3 Rj3 =>
          (branchList 6).foldl (fun acc3 b3 =>
            pairAdd acc3 (jLowBranch 3 j4Leaf b3.1 b3.2 Am3 Em3 Rj3)) (0, 0))
          b2.1 b2.2 Am2 Em2 Rj2)) (0, 0))
      item.2.1 item.2.2 Am1 Em1 Rj1)
    item.1.1 item.1.2 tbLit.ones tbLit.ones 0

def j4EvalList (ls : List ((Nat × Nat) × (Nat × Nat))) : Nat × Nat :=
  ls.foldl (fun acc it => pairAdd acc (j4EvalLvl2 it)) (0, 0)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
