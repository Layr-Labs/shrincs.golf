import ShrincsGolfCandidate.Match.Unsent0Law

/-!
# `alive` and `dead` for every layer (`UnsentLeak5.lean`)

`UnsentLeak3.lean` has `Leak.alive` and `Leak.dead` for layers 1 to 3 (`w.l.val ≠ 0`); `Unsent0Law.lean` has `alive0` and `dead0` for the few-time top `top0` below a leaf of
layer 0. Here they meet: `fts_top0`, **the few-time top of the scheme is `top0`** (`ftsShape u = top0 u` for 16, 32 and 64 owners), so `pairU` is `pair0` there
(`pairU_zero`), and `alive_all`, `dead_all` and `unsent_le_all` (failure at most `pF`) hold without `w.l.val ≠ 0`. This file cannot be `UnsentLeak3.lean`: `Unsent0Law` imports `UnsentFail`, which imports `UnsentLeak3`.
-/

namespace ShrincsGolfCandidate.S2769.Red.Leak

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Signer.U0
open ShrincsGolfCandidate.S2769.Red.Unsent4 ShrincsGolfCandidate.S2769.Red.PkB
open scoped ENNReal

/-- **The few-time top of the scheme is `top0`**, for 16, 32 and 64 owners. -/
theorem fts_top0 : ∀ u < 7, 4 ≤ u → ftsShape u = top0 u := by decide +kernel

/-- Below a leaf of layer 0, the search of `pairU` is that of `pair0`. -/
theorem pairU_zero (w : WotsLeaf) (h0 : w.l.val = 0) (f : Nat → BitVec 256) : pairU (skipOK w.l.val) f w = Leak0.pair0 f w := by
  obtain ⟨h4, h7, -⟩ := Leak0.top_join w h0
  obtain ⟨pos, hp⟩ := Leak0.sub0 w h0
  have e : w.sub.shape = top0 w.sub.height := by
    rw [hp] at h4 h7 ⊢
    exact fts_top0 _ h7 h4
  unfold pairU Leak0.pair0
  rw [e]

/-- `dead` for every layer: layer 0 has `2 ^ -28` (`dead0`), layers 1 to 3 `2 ^ -60`. -/
theorem dead_all (w : WotsLeaf) : 1 / 2 ^ 60 ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] := by
  by_cases h0 : w.l.val = 0
  · have e : (fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none) = fun f => Leak0.pair0 (stream f) w = none :=
      funext fun f => by rw [pairU_zero w h0]
    rw [e]
    exact (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 1).trans (Leak0.dead0 w h0)
  · exact dead w h0

/-- `alive` for every layer. -/
theorem alive_all (w : WotsLeaf) : 1 / 2 ≤ Pr[fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ (TimeN → Rs)] := by
  by_cases h0 : w.l.val = 0
  · have e : (fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome = true) = fun f => (Leak0.pair0 (stream f) w).isSome = true :=
      funext fun f => by rw [pairU_zero w h0]
    rw [e]
    exact Leak0.alive0 w h0
  · exact alive w h0

/-- **Failure of the search below any leaf**: at most `pF` of its layer. Layer 0: `Leak0.fail0` (the few-time top offers `mTop 4 = CR 0 + 100` pairs; the
100 more pay for its lists, `room0` of the sheet); layers 1 to 3: `CapU.unsent_le`. For `CapU.fail_H` and `UnsentBill2.div_fix`. -/
theorem unsent_le_all (w : WotsLeaf) :
    Pr[fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → BitVec 256)] ≤ CapU.pF w.l.val := by
  by_cases h0 : w.l.val = 0
  · have e : (fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none) = fun f => Leak0.pair0 (stream f) w = none :=
      funext fun f => by rw [pairU_zero w h0]
    rw [e, h0]
    exact Leak0.fail0 w h0
  · exact CapU.unsent_le w h0

end ShrincsGolfCandidate.S2769.Red.Leak
