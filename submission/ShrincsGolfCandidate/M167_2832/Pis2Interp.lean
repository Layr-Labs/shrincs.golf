import ShrincsGolfCandidate.M167_2832.SecCircuit
import ShrincsGolfCandidate.M167_2832.Pis2Seed

/-!
# PIS-2 planted PRF answers (`Pis2Interp.lean`)

Definitions used by the PIS-2 circuit overlay (`SecFrame.circuitOverlay`). No field facts are needed:
* `evalAt0123 a`: the starts of chains 0..3 for the coefficient vector `a` (`pisStart`, the order of
  `htSeedVal`);
* `pisCoefOf sv l tr lf`: the coefficients of the WOTS leaf `(l, tr, lf)`, read back from its starts at
  chains 0..3 (`Function.invFun` of `evalAt0123`);
* `pisPrfAns sv b s0 os1`: the answer planted at a PRF cell with seeds `s0`, `os1` and base answer `b`.
  A non-pad leaf gets its coefficients on pairs 0 and 1 and the base answer on pairs `≥ 2`; pad leaves
  and BGS seeds get the M167 answer (`combinePrfAns lo hi = hi ++ lo`);
* `PisShaped v`: every non-pad start lies on the cubic through the starts of the leaf's chains 0..3.

The facts that need the field (`pisCoefOf` of a cubic table is its coefficient vector) are in
`Pis2Sampler.lean`.
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

theorem htL_ge_four (l : Nat) : 4 ≤ htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

/-- Starts of chains 0..3 for the coefficient vector `a`. -/
def evalAt0123 (a : Fin 4 → BitVec 128) : Fin 4 → BitVec 128 :=
  fun i => pisStart (a 0) (a 1) (a 2) (a 3) i.val

/-- Chain `i < 4` of a WOTS leaf at layer `l`. -/
def chainLt4 (l : Nat) (i : Fin 4) : Fin (htL l) := ⟨i.val, lt_of_lt_of_le i.isLt (htL_ge_four l)⟩

/-- Coefficients of the leaf `(l, tr, lf)` read back from its starts at chains 0..3. -/
noncomputable def pisCoefOf (sv : Seed → BitVec 128) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) : Fin 4 → BitVec 128 :=
  Function.invFun evalAt0123 (fun i => sv (.ht l tr lf (chainLt4 l.val i)))

/-- The M167 answer at a PRF cell with seeds `s0`, `os1` (base answer `b`). -/
def m167PrfAns (sv : Seed → BitVec 128) (b : BitVec 256) (s0 : Seed) : Option Seed → BitVec 256
  | some s1 => sv s1 ++ sv s0
  | none => b.extractLsb' 128 128 ++ sv s0

/-- **PIS-2 answer at a PRF cell** with seeds `s0`, `os1` and base answer `b`: the coefficients of a
non-pad leaf on pairs 0 (`c 1 ++ c 0`) and 1 (`c 3 ++ c 2`), the base answer on its pairs `≥ 2`, and the
M167 answer for pad leaves and BGS seeds. -/
noncomputable def pisPrfAns (sv : Seed → BitVec 128) (b : BitVec 256) : Seed → Option Seed → BitVec 256
  | .ht l tr lf ci, os1 =>
      if lf.val < htN l.val then
        (if ci.val = 0 then pisCoefOf sv l tr lf 1 ++ pisCoefOf sv l tr lf 0
         else if ci.val = 2 then pisCoefOf sv l tr lf 3 ++ pisCoefOf sv l tr lf 2
         else b)
      else m167PrfAns sv b (.ht l tr lf ci) os1
  | .bgs11 pos ow lf, os1 => m167PrfAns sv b (.bgs11 pos ow lf) os1

/-- **Cubic shape**: every non-pad start lies on the cubic through the leaf's starts at chains 0..3. -/
def PisShaped (v : CircuitVals) : Prop :=
  ∀ (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)), lf.val < htN l.val →
      v.sv (.ht l tr lf ci) = pisStart (pisCoefOf v.sv l tr lf 0) (pisCoefOf v.sv l tr lf 1)
        (pisCoefOf v.sv l tr lf 2) (pisCoefOf v.sv l tr lf 3) ci.val

/-! ### Unfolding lemmas -/

theorem extractLsb'_append_lo128 (lo hi : BitVec 128) : (hi ++ lo).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add, hi', decide_true, Bool.true_and, ↓reduceIte]

theorem extractLsb'_append_hi128 (lo hi : BitVec 128) : (hi ++ lo).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi', decide_true, Bool.true_and, show ¬ (128 + i < 128) by omega, ↓reduceIte,
    show 128 + i - 128 = i by omega]

theorem pisPrfAns_pair0 (sv : Seed → BitVec 128) (b : BitVec 256) (l : Fin D_LAYERS)
    (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (os1 : Option Seed) (hlf : lf.val < htN l.val) (hci : ci.val = 0) :
    pisPrfAns sv b (.ht l tr lf ci) os1 = pisCoefOf sv l tr lf 1 ++ pisCoefOf sv l tr lf 0 := by
  simp only [pisPrfAns, hlf, hci, ↓reduceIte]

theorem pisPrfAns_pair1 (sv : Seed → BitVec 128) (b : BitVec 256) (l : Fin D_LAYERS)
    (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (os1 : Option Seed) (hlf : lf.val < htN l.val) (hci : ci.val = 2) :
    pisPrfAns sv b (.ht l tr lf ci) os1 = pisCoefOf sv l tr lf 3 ++ pisCoefOf sv l tr lf 2 := by
  simp only [pisPrfAns, hlf, hci, ↓reduceIte]
  exact if_neg (by decide)

theorem pisPrfAns_high (sv : Seed → BitVec 128) (b : BitVec 256) (l : Fin D_LAYERS)
    (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (os1 : Option Seed) (hlf : lf.val < htN l.val) (h0 : ci.val ≠ 0) (h2 : ci.val ≠ 2) :
    pisPrfAns sv b (.ht l tr lf ci) os1 = b := by
  simp only [pisPrfAns, hlf, h0, h2, ↓reduceIte]

theorem pisPrfAns_pad (sv : Seed → BitVec 128) (b : BitVec 256) (l : Fin D_LAYERS)
    (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (os1 : Option Seed) (hlf : ¬ lf.val < htN l.val) :
    pisPrfAns sv b (.ht l tr lf ci) os1 = m167PrfAns sv b (.ht l tr lf ci) os1 := by
  simp only [pisPrfAns, hlf, ↓reduceIte]

theorem pisPrfAns_bgs (sv : Seed → BitVec 128) (b : BitVec 256) (pos : Fin (2 ^ H_TOTAL))
    (ow : Fin 256) (lf : Fin 4) (os1 : Option Seed) :
    pisPrfAns sv b (.bgs11 pos ow lf) os1 = m167PrfAns sv b (.bgs11 pos ow lf) os1 := rfl

/-- The chain start that the PIS-2 leaf computes from the two planted PRF answers of a non-pad leaf. -/
theorem pisStartOf_planted (c : Fin 4 → BitVec 128) (ch : Nat) :
    pisStartOf (c 1 ++ c 0) (c 3 ++ c 2) ch = pisStart (c 0) (c 1) (c 2) (c 3) ch := by
  simp only [pisStartOf, extractLsb'_append_lo128, extractLsb'_append_hi128]

/-- Under `PisShaped`, the planted pair-0 / pair-1 answers of a non-pad leaf give back every start. -/
theorem pisStartOf_pisPrfAns_of_shaped {v : CircuitVals} (hv : PisShaped v) (b0 b1 : BitVec 256)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (hlf : lf.val < htN l.val) (os0 os1 : Option Seed) (ci : Fin (htL l.val)) :
    pisStartOf (pisPrfAns v.sv b0 (.ht l tr lf (chainLt4 l.val 0)) os0)
        (pisPrfAns v.sv b1 (.ht l tr lf (chainLt4 l.val 2)) os1) ci.val = v.sv (.ht l tr lf ci) := by
  rw [pisPrfAns_pair0 v.sv b0 l tr lf _ os0 hlf rfl, pisPrfAns_pair1 v.sv b1 l tr lf _ os1 hlf rfl,
    pisStartOf_planted (pisCoefOf v.sv l tr lf) ci.val]
  exact (hv l tr lf ci hlf).symm


/-- `pisStartOf_pisPrfAns_of_shaped` for any chain indices `c0`, `c2` with values 0 and 2 (the seeds that
`prfFrame` returns for pairs 0 and 1 are `⟨2 * 0, _⟩` and `⟨2 * 1, _⟩`). -/
theorem pisStartOf_pisPrfAns_of_shaped' {v : CircuitVals} (hv : PisShaped v) (b0 b1 : BitVec 256)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (hlf : lf.val < htN l.val) (c0 c2 : Fin (htL l.val)) (h0 : c0.val = 0) (h2 : c2.val = 2)
    (os0 os1 : Option Seed) (ci : Fin (htL l.val)) :
    pisStartOf (pisPrfAns v.sv b0 (.ht l tr lf c0) os0) (pisPrfAns v.sv b1 (.ht l tr lf c2) os1) ci.val =
      v.sv (.ht l tr lf ci) := by
  rw [pisPrfAns_pair0 v.sv b0 l tr lf c0 os0 hlf h0, pisPrfAns_pair1 v.sv b1 l tr lf c2 os1 hlf h2,
    pisStartOf_planted (pisCoefOf v.sv l tr lf) ci.val]
  exact (hv l tr lf ci hlf).symm

end ShrincsGolfCandidate.M167_2832.Pis2
