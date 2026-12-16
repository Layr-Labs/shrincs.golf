-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Single
import ShrincsGolfCandidate.S54W.Slices8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Split
open P512G P512K Lean Meta Elab

def correct (q k : Nat) (K : P512K.T3) (E : P512K.T2) : P512K.T3 := Id.run do
  let mut A := K.toArray.map List.toArray
  for c in [:min 9 (q+1)] do
    for j in [:q-c] do
      let b := q-c-1-j
      let mut row := (A[c]!)[b]!.toArray
      for z in [:q-c-b] do
        let dotE := fun (r : List Nat) => ((r.zipIdx.map fun (x,y) => x * get 0 (get [] E y) z)).sum
        let need := cl (dotE (A[c]!)[b+1]! * 1024) k
        let haveV := dotE row.toList
        if haveV < need then
          let i := min 1 (c+b)
          row := row.set! i (row[i]! + cl (need-haveV) (get 0 (get [] E i) z))
      A := A.modify c fun p => p.set! b row.toList
  return A.toList.map Array.toList

def raises (k t : P512K.T3) : Bool := eqL (eqL (eqL Nat.ble)) k t
elab "raise28" : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R28.S0)
    let e ← rdL (rdL (rdN env) env) env (mkApp (mkConst ``P512S.St.E) (mkConst ``PDW.A91R28.S0))
    let tables := [(Kh0,e),(Kh1,S.n1.E),(Kh2,S.n2.E),(Kh3,S.n1.E),(Kh4,S.n2.E)]
    for ((k,E),i) in tables.zipIdx do
      let v := correct 28 (if i == 0 then 3431 else 4096) k E
      logInfo m!"Kh{i} changed {k != v}"
      addL (ns ++ .mkSimple ("raised" ++ toString i)) v
raise28
theorem up0 : raises Kh0 raised0 = true := by decide +kernel
theorem up1 : raises Kh1 raised1 = true := by decide +kernel
theorem up2 : raises Kh2 raised2 = true := by decide +kernel
theorem up3 : raises Kh3 raised3 = true := by decide +kernel
theorem up4 : raises Kh4 raised4 = true := by decide +kernel
noncomputable def L0r : Ls0 := { Pair54.Wide.L0r with K := [raised0,raised1,raised2,raised3,raised4] }
theorem assemble (q : Nat) (S : P512S.St) (L : Ls0)
    (e0 : (ckS q S.E &. ckS q S.n1.E &. ckS q S.n2.E &. ckS q S.f1.E &. ckS q S.f2.E &. true) = true)
    (e1 : ckL q 3431 (P512G.get [] L.K 0) S.E = true)
    (e2 : ckL q 4096 (P512G.get [] L.K 1) S.n1.E = true)
    (e3 : ckL q 4096 (P512G.get [] L.K 2) S.n2.E = true)
    (e4 : ckL q 4096 (P512G.get [] L.K 3) S.n1.E = true)
    (e5 : ckL q 4096 (P512G.get [] L.K 4) S.n2.E = true)
    : ckV q S L = true := by
  unfold ckV
  rw [e1, e2, e3, e4, e5]
  exact e0
theorem block0 : (ckS 28 PDW.A91R28.S0.E &. ckS 28 PDW.A91R28.S0.n1.E &. ckS 28 PDW.A91R28.S0.n2.E &. ckS 28 PDW.A91R28.S0.f1.E &. ckS 28 PDW.A91R28.S0.f2.E &. true) = true := by decide +kernel
theorem block1 : ckL 28 3431 (P512G.get [] L0r.K 0) PDW.A91R28.S0.E = true := by decide +kernel
theorem block2 : ckL 28 4096 (P512G.get [] L0r.K 1) PDW.A91R28.S0.n1.E = true := by decide +kernel
theorem block3 : ckL 28 4096 (P512G.get [] L0r.K 2) PDW.A91R28.S0.n2.E = true := by decide +kernel
theorem block4 : ckL 28 4096 (P512G.get [] L0r.K 3) PDW.A91R28.S0.n1.E = true := by decide +kernel
theorem block5 : ckL 28 4096 (P512G.get [] L0r.K 4) PDW.A91R28.S0.n2.E = true := by decide +kernel
theorem hV : ckV 28 PDW.A91R28.S0 L0r = true := assemble 28 PDW.A91R28.S0 L0r block0 block1 block2 block3 block4 block5
end Pair54.Split
