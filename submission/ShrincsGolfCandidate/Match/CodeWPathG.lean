-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Lean.Elab.Term
import ShrincsGolfCandidate.S2795.PathMidGen
import ShrincsGolfCandidate.Match.CodeWTA
/-! # Weighted middle code: generator of the local path tables (`CodeWPathG.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PathMidGen.lean` -/
section
/-! # Local tables of the middle rounds as numerals, computed while a file is elaborated (`PathMidGen.lean`)

Nothing here is trusted: `lawC` and `Kchk` check the tables in the kernel. -/
open Lean
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok midE midZ run0_ok run1_ok start_ok
open P512L hiding TT ckT cka gt lawC own pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitLocal
/-- Exact numerators of `lawC` at load 28, `70000` bits for each own load `a < 8` and foreign load `b ≤ 28`. -/
noncomputable def midZ (m W : ℕ) : ℕ := fN (Nat.pow 2 W) fun B => fN (Nat.pow B 12) fun Y => f3 (mp (mp (mp (gt m B))) TT) fun G =>
  f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL => f2 (P512L.own LL 1) fun AP => f2 (P512L.own LL 2) fun AN =>
  f2 (frn 28 Y) fun F => pk2 28 70000 (tab 8 fun a => tab 29 fun b => Nat.sub (zp AP F a b) (zp AN F a b))
/-- `[s][a][x]`: the law in 12 slots of `WK` bits, rounded up at `2 ^ 24`; row 8 is binomial. -/
def midE (m W WK Z : ℕ) : Expr := Id.run do
  let nat := mkConst ``Nat
  let mut K := #[]
  for s in [0:29] do
    let mut R := #[]
    for a in [0:min s 8 + 1] do
      let z := (Z >>> (70000 * (29 * a + (s - a)))) % 2 ^ 70000
      let d := 255 ^ (m + a)
      R := R.push (lsE nat ((List.range (s + 1)).map fun x => mkRawNatLit (if a = 8 then Nat.choose s x * 7 ^ (s - x) * 2 ^ 24 else if a + x = 0 then 0 else
        (List.range 12).foldl (fun n e => n + (((z >>> (W * (12 * x + e))) % 2 ^ W * 2 ^ 24 + d - 1) / d) <<< (WK * e)) 0)))
    K := K.push (lsE (ltE nat) R.toList)
  return lsE (ltE (ltE nat)) K.toList
end PWE
open Lean in
open Elab in
open Term in
/-- `midKW% m W WK`: the local table for moment `m`. -/
elab "midKW%" m:num W:num WK:num : term => do
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} (mkApp2 (Lean.mkConst ``PWE.midZ) (mkRawNatLit m.getNat) (mkRawNatLit W.getNat)) | throwError "no numeral"
  return PWE.midE m.getNat W.getNat WK.getNat N
end
