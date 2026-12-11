import Lean
import ShrincsGolfCandidate.S2795.MeanTab
import ShrincsGolfCandidate.Match.CodeWBig
import ShrincsGolfCandidate.Match.CodeWMeanThy
section

/-!
# States of the mean tables, computed while a file is elaborated (`CodeWMeanGen.lean`, copy of `S2795/MeanGen.lean`)

`meanLoad q W` runs the recursion for `q` signatures on native numbers and stores the packed states before rounds 1 to 14 as numerals, in `Gs` and `Rs`.
Nothing here is trusted: the kernel checks every state (`MeanProg.lean`).
-/

namespace MeanWGen
open Lean Elab Command
def mk (w : Nat) : Nat := (1 <<< w) - 1
def sl (W P i : Nat) : Nat := (P >>> (W * i)) &&& mk W
abbrev Tb := Array (Array (Array (Array Nat)))
def hor (W : Nat) (l : Array Nat) : Nat := l.foldl (fun r a => (r <<< W) + a) 0
/-- One round: rows `G`, `R` (index `h`), law table packed as `[s][a][e]`. `f h s cells cap` is collected. -/
def rows (W L M q CS t : Nat) (K : Array (Array (Array Nat))) (G R : Array Nat) : Array (Array (Array Nat × Nat)) := Id.run do
  let c := 2 ^ L - t
  let mut G := G
  let mut R := R
  let mut out := #[]
  let pw := (Array.range (q + 1)).map fun s => (t + (c <<< W)) ^ s
  for h in [0:q+1] do
    let mut U := (Array.range (q + 1 - h)).map fun k => (G[k]! &&& mk (8 * W)) + (R[k]! <<< (8 * W))
    let mut row := #[]
    for o in [0:q+1-h] do
      let s := q - h - o
      let cp := if 8 ≤ s ∨ CS ≤ s then (sl W (pw[s]! * U[0]!) s >>> (L * q)) + 1 else 0
      let cs := if s < CS then K[s]!.map fun k => Id.run do
            let mut z := 0
            for e in [0:k.size] do z := z + k[e]! * U[e]!
            return (sl W z s >>> (M + L * (h + o))) + 1
          else #[cp, cp, cp, cp, cp, cp, cp, cp]
      row := row.push (cs, cp)
      U := (Array.range (U.size - 1)).map fun k => c * U[k]! + t * U[k+1]!
    out := out.push row
    G := (Array.range (G.size - 1)).map fun k => c * G[k]! + (G[k]! >>> (8 * W)) + (t - 1) * G[k+1]!
    R := (Array.range (R.size - 1)).map fun k => c * R[k]! + (R[k]! >>> W) + (t - 1) * R[k+1]!
  return out
def pack (W q : Nat) (x : Array (Array (Array Nat × Nat))) : Array Nat × Array Nat := Id.run do
  let mut Gs := #[]
  let mut Rs := #[]
  for h in [0:q+1] do
    let mut g := 0
    let mut r := 0
    for s in [0:q+1-h] do
      let (cs, cp) := (x[h]!)[q-h-s]!
      for a in [0:min 8 (s+1)] do g := g + (cs.getD a 0 <<< (W * (a + 8 * (s - a))))
      if 8 ≤ s then r := r + (cp <<< (W * (s - 8)))
    Gs := Gs.push g
    Rs := Rs.push r
  return (Gs, Rs)
def start (W E q : Nat) (l : Array Nat) : Array Nat × Array Nat :=
  ((Array.range (q + 1)).map fun h => Id.run do
      let mut g := 0
      for s in [0:q+1-h] do
        for a in [0:min 8 (s+1)] do g := g + (l[a]! <<< (W * (a + 8 * (s - a))))
      return g,
    (Array.range (q + 1)).map fun h => Id.run do
      let mut r := 0
      for s in [8:q+1-h] do r := r + (1 <<< (W * (s - 8) + E))
      return r)
def qnat (a : Array Nat) : Expr := a.foldr (fun n l => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (big n) l) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def dfn (n : Name) (a : Array Nat) : CommandElabM Unit := liftCoreM <| addDecl (.defnDecl {
  name := n, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Nat), value := qnat a, hints := .abbrev, safety := .safe })
def kt (W : Nat) (T : List (List (List (List Nat)))) : Array (Array (Array Nat)) :=
  (T.map fun r => (r.map fun k => (k.map fun l => hor W l.toArray).toArray).toArray).toArray
def lls (n : Name) (ns : Array Name) : CommandElabM Unit :=
  let t := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let v := ns.foldr (fun n l => mkApp3 (mkConst ``List.cons [0]) t (mkConst n) l) (mkApp (mkConst ``List.nil [0]) t)
  liftCoreM <| addDecl (.defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``List [0]) t, value := v, hints := .abbrev, safety := .safe })
open ShrincsGolfCandidate.CodeW.Mean in
elab "meanLoadW" q:num W:num : command => do
  let (q, W, E, M) := (q.getNat, W.getNat, 160, 50)
  let (km, k1) := (kt W tM, kt W t1)
  let mut st := start W E q l14.toArray
  let nm := (← getCurrNamespace)
  let g (r : Nat) := nm ++ .mkSimple s!"Gl{r}"
  let h (r : Nat) := nm ++ .mkSimple s!"Rl{r}"
  dfn (g 0) #[]; dfn (h 0) #[]
  dfn (g 14) st.1; dfn (h 14) st.2
  for i in [1:14] do
    let r := 14 - i
    st := pack W q (if 2 ≤ r then rows W 3 M q 16 1 km st.1 st.2 else rows W 4 M q 20 2 k1 st.1 st.2)
    dfn (g r) st.1; dfn (h r) st.2
  lls (nm ++ `Gs) ((Array.range 15).map g); lls (nm ++ `Rs) ((Array.range 15).map h)
end MeanWGen

end

section

/-!
# One load (`CodeWMeanLoad.lean`, copy of `S2795/MeanLoad.lean`)

Certifies the law tables in the kernel and states the checks of one load: `ckM` (slot sizes), `okS` (last round), `ckR` (rounds 1 to 13), `ck0` (round 0).
-/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

noncomputable def gr (Gs : List (List Nat)) (r : Nat) : Nat → Nat := nth 0 (nth [] Gs r)
noncomputable def ckM (q W : Nat) (Gs : List (List Nat)) : Bool :=
  all 14 fun r => cond (Nat.beq (len (nth [] Gs (Nat.succ r))) (Nat.succ q)) (okM W 161 (Nat.mul 8 (Nat.succ q)) (gr Gs (Nat.succ r)) q) false
noncomputable def ckR (q W : Nat) (Gs Rs : List (List Nat)) (r : Nat) : Bool :=
  all (Nat.succ q) (cond (Nat.ble 2 r) (okR W 3 50 q 16 7 1 (lt tM) (gr Gs (Nat.succ r)) (gr Rs (Nat.succ r)) (gr Gs r) (gr Rs r))
    (okR W 4 50 q 20 14 2 (lt t1) (gr Gs (Nat.succ r)) (gr Rs (Nat.succ r)) (gr Gs r) (gr Rs r)))
/-- Route `k`: weights of the first owners, row of `t0`. -/
noncomputable def ck0 (q W : Nat) (Gs Rs : List (List Nat)) (t0' : Nat) (t1' : Nat) (t2' : Nat) : Bool :=
  cond (ok0 160 q t0' 4 28 32 (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) 0))
    (cond (ok0 160 q t1' 2 30 32 (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) 0)) (ok0 160 q t2' 2 30 32 (cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) 1)) false) false

/-! ### Law tables -/

theorem parM (r : ℕ) (h2 : 2 ≤ r) (h14 : r < 14) : Par r 3 8 255 wM := by
  have h : ∀ r < 14, 2 ≤ r → roundL r = 3 ∧ ml (r + 1) = 8 ∧ roundN r = 255 ∧ words r = wM := by decide +kernel
  obtain ⟨a, b, c, d⟩ := h r h14 h2
  exact ⟨a, b, c, d, by decide +kernel, by decide +kernel⟩
theorem par1 : Par 1 4 8 167 w1 := ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem par0 : Par 0 4 4 173 w0 := ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem parL : Par 14 2 8 143 wL := ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Mean
end
