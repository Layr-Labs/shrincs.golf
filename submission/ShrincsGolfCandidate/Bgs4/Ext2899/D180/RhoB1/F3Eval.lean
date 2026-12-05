import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Eval

/-!
# RHO-B1 · Fast packed `F3` DFS evaluator (`9L5`, 260 slots = `5 × 52`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

def XB52 : Nat := XB ^ 52

def horner8_10 (x : Nat) : Nat × Nat × Nat :=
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
  (h8, h9, h10)

def hornerD62 (D62 : Nat) : Nat × Nat × Nat :=
  if D62 == 0 then (1, 1, 1) else horner8_10 (D62 * XB)

def packF3Block (pA F : Nat) (hs : Nat × Nat × Nat) : Nat :=
  let (h8, h9, h10) := hs
  let b0 := h10
  let b1 := F * h9
  let b2 := pA * h9
  let b345 := (F * F + XB8 * (pA * (F + XB8 * pA))) * h8
  pA * (b0 + XB10 * (b1 + XB9 * (b2 + XB9 * b345)))

def packF3All5 (pA F0 F1 F2 F3 F4 : Nat)
    (hs0 hs1 hs2 hs3 hs4 : Nat × Nat × Nat) : Nat :=
  let v4 := packF3Block pA F4 hs4
  let v3 := packF3Block pA F3 hs3 + XB52 * v4
  let v2 := packF3Block pA F2 hs2 + XB52 * v3
  let v1 := packF3Block pA F1 hs1 + XB52 * v2
  packF3Block pA F0 hs0 + XB52 * v1

def f3LeafNeg (Am Em : Nat) (F0 F1 F2 F3 F4 : Nat)
    (hs0 hs1 hs2 hs3 hs4 : Nat × Nat × Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, c, acc =>
    let Am5 := Am &&& pqP pqLit 5 c
    if Am5 == 0 then f3LeafNeg Am Em F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4 n (c + 1) acc
    else
      let Em5 := Em &&& pqQ pqLit 5 c
      if Em5 == 0 then f3LeafNeg Am Em F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4 n (c + 1) acc
      else
        let v := pop Em5 * packF3All5 (pop Am5) F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4
        f3LeafNeg Am Em F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4 n (c + 1) (acc + v)

def f3Leaf (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  if Am == 0 || Em == 0 then (0, 0)
  else
    let (F0, F1, F2, F3, F4) := F
    let hs0 := hornerD62 (D - F0)
    let hs1 := hornerD62 (D - F1)
    let hs2 := hornerD62 (D - F2)
    let hs3 := hornerD62 (D - F3)
    let hs4 := hornerD62 (D - F4)
    let pos := pop Em * packF3All5 (pop Am) F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4
    let neg := f3LeafNeg Am Em F0 F1 F2 F3 F4 hs0 hs1 hs2 hs3 hs4 8 1 0
    (pos, neg)

def setF5 (k v : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (v, F.2.1, F.2.2.1, F.2.2.2.1, F.2.2.2.2)
  | 1 => (F.1, v, F.2.2.1, F.2.2.2.1, F.2.2.2.2)
  | 2 => (F.1, F.2.1, v, F.2.2.2.1, F.2.2.2.2)
  | 3 => (F.1, F.2.1, F.2.2.1, v, F.2.2.2.2)
  | _ => (F.1, F.2.1, F.2.2.1, F.2.2.2.1, v)

def getF5 (k : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat :=
  match k with
  | 0 => F.1
  | 1 => F.2.1
  | 2 => F.2.2.1
  | 3 => F.2.2.2.1
  | _ => F.2.2.2.2

def f3Branch (k : Nat) (next : Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat → Nat × Nat)
    (c Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  if c == 0 then
    let pA := pop Am
    next Am Em (D + wt5 k * pA) (setF5 k pA F)
  else
    let Am1 := Am &&& pqP pqLit k c
    let Em1 := Em &&& pqQ pqLit k c
    if Am1 == 0 || Em1 == 0 then (0, 0)
    else pairSwap (next Am1 Em1 D (setF5 k 0 F))

def f3Step4 (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (List.range 6).foldl (fun acc c => pairAdd acc (f3Branch 4 f3Leaf c Am Em D F)) (0, 0)

def f3Step3 (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (List.range 7).foldl (fun acc c => pairAdd acc (f3Branch 3 f3Step4 c Am Em D F)) (0, 0)

def f3Step2 (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (List.range 8).foldl (fun acc c => pairAdd acc (f3Branch 2 f3Step3 c Am Em D F)) (0, 0)

def f3Step1 (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (List.range 7).foldl (fun acc c => pairAdd acc (f3Branch 1 f3Step2 c Am Em D F)) (0, 0)

def f3Step0 (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) : Nat × Nat :=
  (List.range 6).foldl (fun acc c => pairAdd acc (f3Branch 0 f3Step1 c Am Em D F)) (0, 0)

def f3EvalLvl2 (item : Nat × Nat) : Nat × Nat :=
  f3Branch 0 (fun Am1 Em1 D1 F1 => f3Branch 1 f3Step2 item.2 Am1 Em1 D1 F1)
    item.1 tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0)

def f3EvalList (ls : List (Nat × Nat)) : Nat × Nat :=
  ls.foldl (fun acc item => pairAdd acc (f3EvalLvl2 item)) (0, 0)

def f3Lvl2All : List (Nat × Nat) :=
  (List.range 6).flatMap fun c0 => (List.range 7).map fun c1 => (c0, c1)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
