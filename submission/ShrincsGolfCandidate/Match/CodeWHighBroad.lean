-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighGrid
import ShrincsGolfCandidate.Match.CodeWJ9Cost

/-! Compare the checked high prefix against the window charges. -/
namespace Pair54.Row.Live.High.Cache.Slice
open ShrincsGolfCandidate.J9.Stride91.Price.Grid (upper)

set_option Elab.async false
set_option maxHeartbeats 3000000
variable {i q : ℕ}

theorem numerator_eq (hi : i < 3) (lo : 29 ≤ q) (hq : q ≤ 38) :
    numerator i q = upper i q := by
  interval_cases i <;> interval_cases q <;> decide +kernel

theorem grid_ceilings (hi : i < 3) (lo : 29 ≤ q) (hq : q ≤ 38) :
    marginal (owners i) q 1 ≤ Loss.units 200 (upper i q) := by
  rw [← numerator_eq hi lo hq]
  exact ceilings hi lo hq

end Pair54.Row.Live.High.Cache.Slice

/-! Split the two head draws at large loads. Only the broad book is
needed for the shared U32 endpoint. -/
namespace Pair54.Row.Live.High.Cache.Slice
open Flow Pack
open ShrincsGolfCandidate.J9.Stride91.Price.Grid (upper)
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Propose one vector per pair of owner and visitor counts at round
zero or one. The other axis of the free draws is packed in blocks of n+1. -/
def proposeHead (q book : Nat) (v : Rows) : Rows := Id.run do
  let mask := 2^256-1
  let ones := (Array.range ((q+2)^2/4+1)).map fun n => (2^(448*(n+1))-1)/(2^448-1)
  let round (s n z : Nat) := ((z+(2^s-1)*ones[n]!) >>> s) &&& (mask*ones[n]!)
  let rate := propose book 1
  let v := v.toArray
  let t := if book == 0 then 4 else 2
  let cutoff := if book == 0 then 18 else 12
  let size := if book == 0 then 15 else 12
  let mut back := #[]
  for i in [:q+1] do
    let mut low := (Array.range (q-i+1)).map fun b =>
      (v[i+b]!)[if i+b ≤ size then i else 0]!
    let mut col := Array.replicate (q-i+1) 0
    for h in [:q-i+1] do
      let mut x := low[0]!
      for o in [:q-i-h+1] do
        let n := h+o
        let mut y := col[n]!
        for j in [:q-i-n+1] do
          y := y + (((x >>> (448*j)) &&& mask) <<< (448*(h+(n+1)*j)))
        col := col.set! n y
        x := round 4 (q-i-n-1) ((16-t)*x+t*(x >>> 448))
      for b in [:q-i-h] do
        let prev := low[b]!
        low := low.set! b (round 4 (q-i-h-b-1) ((16-t)*prev+(t-1)*(prev >>> 448)+low[b+1]!))
    back := back.push col
  let mut out := #[]
  for m in [:q+1] do
    let n := q-m
    let mut f := (Array.range (m+1)).map fun i => (back[i]!)[n]!
    let bits := 448*(n+1)
    if m > cutoff then
      for d in [:m] do
        for i in [:m-d] do
          let x := f[i]!
          f := f.set! i (round 4 ((n+1)*(m-d-i)-1) ((16-t)*x+(t-1)*(x >>> bits)+f[i+1]!))
      out := out.push (if m < 16 then 0 :: List.replicate m f[0]! else [f[0]!])
    else
      let mut row := #[]
      for a in [:m+1] do
        let cs := (rate[m]!)[a]!
        let mut x := 0
        for i in [:m+1] do
          for j in [:m-i+1] do
            x := x + ((cs >>> (177*slot m i j)) % 2^177)*((f[i]! >>> (bits*j)) % 2^bits)
        row := row.push (if a == 0 && m < 16 then 0 else round 176 n x)
      out := out.push row.toList
  return out.toList

def suggestHead (q book : Nat) := proposeHead q book (suggest q 12)

elab "broadState " id:ident q:num : command =>
  Split.proofTable id.getId (suggestHead q.getNat 3)

noncomputable section

def broadAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 15) a 0)

def finalPrice (q U : ℕ) (tab : Rows) :=
  launch q (weights U) (Pack.step q 0 start1 (broadAt tab))

variable {q U : ℕ} {tab head : Rows}

theorem broad_eq (ne : U ≠ 16) (h : Middle q 12 tab)
    (test : same q (Pack.step q 1 broad1 (readAt tab)) (broadAt head) = true) :
    Pack.cost U q 1 = finalPrice q U head := by
  have b := transfer test (step_ok (by decide : (1 : Fin 15).val ≤ 2)
    bound_broad1 (by decide : 12 < 14) h)
  have f := step_ok (by decide : (0 : Fin 15).val ≤ 2) bound_start1 (by decide : 13 < 14) b
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  rw [cost_eq (.inl rfl),← fee_eq (.inl rfl),fee,if_neg ne]
  simp only [price,top,grid,if_neg ne]
  exact (start_ok f _ hw (show 0+0+0+q ≤ q by omega)).read.symm

midState m43a 43 3
theorem partA : Middle 43 3 m43a := initial (by decide) (by decide +kernel)
midState m43b 43 6
theorem partB : Middle 43 6 m43b := nextState (n := 3) partA (by decide) (by decide +kernel)
midState m43c 43 9
theorem partC : Middle 43 9 m43c := nextState (n := 3) partB (by decide) (by decide +kernel)
midState m43 43 12
theorem mid43 : Middle 43 12 m43 := nextState (n := 3) partC (by decide) (by decide +kernel)

broadState head43 43
theorem test43 : same 43 (Pack.step 43 1 broad1 (readAt m43)) (broadAt head43) = true := by
  decide +kernel
theorem last43 : finalPrice 43 32 head43 ≤ upper 1 43 * 2^48 := by decide +kernel

theorem cost43 : Pack.cost 32 43 1 ≤ upper 1 43 * 2^48 := by
  rw [broad_eq (U := 32) (by decide) mid43 test43]
  exact last43

theorem ceiling43 : marginal (owners 1) 43 1 ≤ Loss.units 200 (upper 1 43) :=
  (high_fit cost43).bound (PWK.owner_route (by decide : 1 < 3)) (.inl rfl)

end

theorem high_of_rest (rest : ∀ i < 3, ∀ q, (39 ≤ q ∧ q ≤ 44) ∨ q ∈ [48,52,56,64,128] →
    (i ≠ 1 ∨ q ≠ 43) → marginal (owners i) q 1 ≤ Loss.units 200 (upper i q)) :
    ShrincsGolfCandidate.CodeW.HighMeans upper := by
  intro i hi q hq
  by_cases e : i = 1 ∧ q = 43
  · obtain ⟨rfl,rfl⟩ := e
    exact ceiling43
  rcases hq with ⟨lo,up⟩|last
  · by_cases s : q ≤ 38
    · exact grid_ceilings hi lo s
    · exact rest i hi q (.inl ⟨by omega,up⟩) (by omega)
  · exact rest i hi q (.inr last) (by omega)

end Pair54.Row.Live.High.Cache.Slice
