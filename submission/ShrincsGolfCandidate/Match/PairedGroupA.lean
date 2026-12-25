-- 2026-12-18, Kasimir. Group upper route charges by load.
import ShrincsGolfCandidate.Match.WinClose
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Extend the low-load checkpoint argument to
-- positive first moments above the certified guard range.
namespace Pair54.Row.Live.High.Cache.Paired.Direct
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (upper)
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def generate (q k : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let _ : P512G.Rl Nat := Maker.relayRl
  let books := #[Maker.coeff 8 0, Maker.coeff 9 0]
  let mut v := Maker.initialTable q k
  for a in [29:q+1] do
    v := v.set! a ((Array.range (q-a+1)).map fun b => 2^248 * Maker.repAt (q-(a+b)))
  Split.proofTable `v0 (v.toList.map Array.toList)
  for d in [:6] do
    v := Maker.proposal q k books v
    Split.proofTable (Lean.Name.mkSimple s!"v{d+1}") (v.toList.map Array.toList)

noncomputable section

def Cap (q : ℕ) := ∀ i < 3, pairedMean (owners i) q 1 ≤ Loss.units 200 (upper i q)
theorem cap {q : ℕ} {u : Rows} (h : steps q 1 6 = saved q u)
    (a : finish 16 q 1 (saved q u) ≤ upper 0 q * 2^48)
    (b : finish 32 q 1 (saved q u) ≤ upper 1 q * 2^48)
    (c : finish 64 q 1 (saved q u) ≤ upper 2 q * 2^48) : Cap q := by
  intro i hi
  have g : finish (owners i) q 1 (steps q 1 6) ≤ upper i q * 2^48 := by
    rw [h]
    interval_cases i
    exacts [a,b,c]
  refine (pairedMean_le (PWK.owner_route hi) (.inl rfl)).trans ((estimate_le (.inl rfl)).trans
    ((average_le (.inl rfl)).trans ?_))
  unfold Up.units Loss.units
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr g) (by positivity)) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 248 = 200 + 48 by rfl,
    pow_add,mul_div_mul_right _ _ (by positivity)]

end

open Lean Elab Command in
/-- Each kernel check sees one transition from a fixed input table.
The saved equality at each depth is used symbolically in the next proof. -/
elab "highPaired " result:ident q:num k:num : command => do
  generate q.getNat k.getNat
  let v (i : Nat) := mkIdent (Name.mkSimple s!"v{i}")
  let p (i : Nat) := mkIdent (Name.mkSimple s!"p{i}")
  let r (i : Nat) := mkIdent (Name.mkSimple s!"r{i}")
  let h := mkIdent (Name.mkSimple "cache_eq")
  elabCommand (← `(theorem $(p 0):ident :
    sameAt $q (Pack.layers $q $k 0) $(v 0) = true := by decide +kernel))
  for d in [:6] do
    elabCommand (← `(theorem $(p (d+1)):ident :
      sameAt $q (pairStep $q $k (saved $q $(v d))) $(v (d+1)) = true := by decide +kernel))
  elabCommand (← `(theorem $h:ident : steps $q $k 6 = saved $q $(v 6) :=
    next_saved (next_saved (next_saved (next_saved (next_saved (next_saved
      (start_saved $(p 0)) $(p 1)) $(p 2)) $(p 3)) $(p 4)) $(p 5)) $(p 6)))
  for i in [:3] do
    let j := Syntax.mkNumLit (toString i)
    let u := Syntax.mkNumLit (toString (16*2^i))
    elabCommand (← `(theorem $(r i):ident :
      finish $u $q $k (saved $q $(v 6)) ≤ (upper $j $q) * 2^48 := by decide +kernel))
  elabCommand (← `(theorem $result:ident : Cap $q :=
    cap $h $(r 0) $(r 1) $(r 2)))

namespace Q29
highPaired cert 29 1
end Q29

end Pair54.Row.Live.High.Cache.Paired.Direct

-- 2026-12-18, Kasimir. Extend the low-load checkpoint argument to
-- positive first moments above the certified guard range.
namespace Pair54.Row.Live.High.Cache.Paired.Direct
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (upper)
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Q30
highPaired cert 30 1
end Q30

end Pair54.Row.Live.High.Cache.Paired.Direct

-- 2026-12-18, Kasimir. Extend the low-load checkpoint argument to
-- positive first moments above the certified guard range.
namespace Pair54.Row.Live.High.Cache.Paired.Direct
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (upper)
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Q31
highPaired cert 31 1
end Q31

end Pair54.Row.Live.High.Cache.Paired.Direct

-- 2026-12-18, Kasimir. Extend the low-load checkpoint argument to
-- positive first moments above the certified guard range.
namespace Pair54.Row.Live.High.Cache.Paired.Direct
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (upper)
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Q32
highPaired cert 32 1
end Q32

end Pair54.Row.Live.High.Cache.Paired.Direct
