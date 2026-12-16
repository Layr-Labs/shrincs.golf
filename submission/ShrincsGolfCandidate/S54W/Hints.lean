-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Digits6
import ShrincsGolfCandidate.S2795.PairCk
namespace PairCk
open Lean Elab Command PairLit
elab "pair54" q:num KT:ident TS:ident SQ:ident TJ:ident K2:ident l:("[" num,* "]")* : command => do
  let q := q.getNat
  let val := fun (i : Ident) => do
    let n ← liftCoreM (realizeGlobalConstNoOverload i)
    return ((← getConstInfo n).value? (allowOpaque := true)).getD (mkConst n)
  let T : Lc := ⟨rd3 (← val KT), rd3 (← val TS), rd3 (← val SQ), rd2 (← val TJ), rd2 (← val K2)⟩
  let l : Array (Array Nat) := l.map fun s => s.raw[1].getSepArgs.map fun x => x.isNatLit?.getD 0
  let s := l.getD 0 #[]
  let row := fun i => let r := l.getD i #[]; build q fun c b _ => r.getD (if c < 8 then c else 8 + b) 0
  let g := l.getD 5 #[]
  let z := build q fun _ _ _ => 0
  let wz := wHint q 65536 65536
  let Z := fun t ge => (⟨tri q fun _ _ => 0, 65536, 65536, 65536, Array.replicate (q + 1) 0, wz, t, ge⟩ : Fm)
  let gg := fun x y => g.getD x 0 * g.getD y 0
  let mut S : Sta := ⟨row 1, z, z, row 3, row 4, row 2, z, tri q fun x y => cup (gg x y) (2 ^ s.getD 8 0), s.getD 0 0, s.getD 1 0, s.extract 2 8, #[Z 0 (s.getD 12 0), Z 0 (s.getD 12 0)],
    #[⟨tri q gg, 65536, 65536, 65536, g, wz, s.getD 10 0, s.getD 9 0⟩, Z (s.getD 11 0) (s.getD 12 0)]⟩
  store 12 S
  for i in [0:(l.size - 6) / 2] do
    let r := 11 - i
    let p := l.getD (6 + 2 * i) #[]
    let (S', R, pe, np) := rnd q T S p (l.getD (7 + 2 * i) #[])
    let mut f := S'.n.getD 0 default
    let mut g := f.g
    for x in [0:q+1] do
      for y in [0:min (x+1) (q-x+1)] do
        let n := max (at2 f.E x y) (at2 f.E y x)
        if g.getD x 0 * g.getD y 0 < n then
          let a := if x == y then rootY n 0 else cup n (g.getD y 0)
          g := g.set! x a
    f := { f with g := g }
    S := { S' with n := S'.n.set! 0 f }
    -- S0 feeds the next generator directly. Pack only the internal checkpoints.
    if q ≥ 26 && r > 0 then
      storeWith (fun V => Pair54.Digits6.rows64 (V.toList.map fun R => R.toList.map Array.toList)) r S
    else store r S
    let ns ← getCurrNamespace
    let k := fun i => mkRawNatLit (p.getD i 0)
    let ks := fun a b => (Array.range (b - a)).map fun i => k (a + i)
    add (ns ++ Name.mkSimple s!"P{r}") (mkConst ``P512S.Par) <| mkAppN (mkConst ``P512S.Par.mk) <| ks 0 9 ++ #[mkAppN (mkConst ``PD0.MSc.mk) (ks 9 15)] ++ ks 15 20 ++
      #[l1 R, l1 pe, l1 np] ++ ks 20 32
end PairCk
