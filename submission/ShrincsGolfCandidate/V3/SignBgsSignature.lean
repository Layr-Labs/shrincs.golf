import ShrincsGolfCandidate.V3.SignBgsRefinement

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsSignature
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode SignBgsRefinement

def roundExponent (d : HMsgDecoded) (ri : Fin 8) (i : Nat) : Nat :=
  if hr : ri.val < 7 then
    if hi : i < 7 then unrankCw6 (d.cws6 ⟨ri.val, hr⟩) ⟨i, hi⟩ else 0
  else
    if hi : i < 6 then unrankCw5 d.cw7 ⟨i, hi⟩ else 0

theorem roundExponent_le (d : HMsgDecoded) (ri : Fin 8) (i : Nat)
    (hi : i ≤ Spec.bgsDepth ri.val) : roundExponent d ri i ≤ Spec.bgsCAt ri.val i := by
  by_cases hr : ri.val = 7
  · have hh : ¬ ri.val < 7 := by omega
    have hi' : i < 6 := by simp [Spec.bgsDepth, hr] at hi; omega
    simpa only [roundExponent, dif_neg hh, dif_pos hi', Spec.bgsCAt, if_pos hr] using unrankCw5_bounds d.cw7 ⟨i, hi'⟩
  · have hh : ri.val < 7 := by have := ri.isLt; omega
    have hi' : i < 7 := by simp [Spec.bgsDepth, hr] at hi; omega
    simpa only [roundExponent, dif_pos hh, dif_pos hi', Spec.bgsCAt, if_neg hr] using
      unrankCw6_bounds (d.cws6 ⟨ri.val, hh⟩) ⟨i, hi'⟩

def roundOwnerCount (ri : Fin 8) : Nat := if ri.val = 0 then 16 else 64

abbrev roundSigBase (ri : Fin 8) : Nat := 0xd0 + 112 * ri.val

def roundGuard (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) : Node129 :=
  bgsSavedGuard h seed (BitVec.ofNat 64 d.treeIdx.val) ri.val (targetOwner d ri) (d.leafAt ri) (roundExponent d ri)

def roundEdge (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) : Nat → Node129 :=
  let tree := BitVec.ofNat 64 d.treeIdx.val
  bgsSavedEdge h seed tree ri.val (targetOwner d ri) (d.leafAt ri) (Spec.bgsNextRootsF h seed tree ri.val) (roundExponent d ri)

structure BgsRoundStored (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  guard : MemNode s (roundSigBase ri) (node129To128 (roundGuard h seed d ri))
  guardTrit : MemTrit s (7 * ri.val) (roundGuard h seed d ri).2.2
  edges : ∀ j < Spec.bgsDepth ri.val,
    MemNode s (bgsEdgeDst (roundSigBase ri) ri.val j) (node129To128 (roundEdge h seed d ri j))
  edgeTrits : ∀ j < Spec.bgsDepth ri.val,
    MemTrit s (7 * ri.val + (Spec.bgsDepth ri.val - j)) (roundEdge h seed d ri j).2.2

def signedRound6 (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 7) : Spec.BgsRound6Sig :=
  let ow := if h0 : ri.val = 0 then d.uIdx.val else (d.leaves6 ⟨ri.val - 1, by omega⟩).val
  Spec.bgsSignRound6F h seed (BitVec.ofNat 64 d.treeIdx.val) ri ow (d.leaves6 ri).val (d.cws6 ri)

def signedRound5 (h : Hash) (seed : Node) (d : HMsgDecoded) : Spec.BgsRound5Sig :=
  Spec.bgsSignRound5F h seed (BitVec.ofNat 64 d.treeIdx.val) (d.leaves6 ⟨6, by decide⟩).val d.leaf7.val d.cw7

def widenRound (r : Fin 7) : Fin 8 := ⟨r.val, r.isLt.trans (by decide)⟩

theorem round6Guard (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) :
    roundGuard h seed d (widenRound r) = (signedRound6 h seed d r).guard := by
  have hn := r.isLt
  have hr : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  unfold roundGuard bgsSavedGuard signedRound6 Spec.bgsSignRound6F roundExponent widenRound
  simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hr, dif_pos hn, Fin.val_mk, BgsCode.bgsC6,
    HMsgDecoded.leafAt, targetOwner, dif_pos hprev, dif_pos (by decide : 6 < 7)]

theorem round5Guard (h : Hash) (seed : Node) (d : HMsgDecoded) :
    roundGuard h seed d 7 = (signedRound5 h seed d).guard := by
  rfl

theorem round6Edge (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) (j : Fin 6) :
    roundEdge h seed d (widenRound r) (5 - j.val) = (signedRound6 h seed d r).edges j := by
  have hn := r.isLt
  have hr : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  have hj : 5 - j.val < 7 := by omega
  unfold roundEdge bgsSavedEdge signedRound6 Spec.bgsSignRound6F roundExponent edgeSibling widenRound
  simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hr, dif_pos hn, dif_pos hj, Fin.val_mk,
    HMsgDecoded.leafAt, targetOwner, dif_pos hprev, Nat.reduceSub]

theorem round5Edge (h : Hash) (seed : Node) (d : HMsgDecoded) (j : Fin 5) :
    roundEdge h seed d 7 (4 - j.val) = (signedRound5 h seed d).edges j := by
  have hj : 4 - j.val < 6 := by omega
  unfold roundEdge bgsSavedEdge signedRound5 Spec.bgsSignRound5F roundExponent edgeSibling
  simp only [Spec.bgsDepth, Spec.bgsCAt, HMsgDecoded.leafAt, targetOwner,
    dif_pos hj]
  rfl

/-- The 55 BGS chain trits produced by rounds `0..7` (7 trits per round `0..6`, 6 trits for round `7`). -/
def bgsChainTrit (h : Hash) (seed : Node) (d : HMsgDecoded) (j : Fin 55) : Fin 3 :=
  if hj : j.val < 49 then
    let ri : Fin 7 := ⟨j.val / 7, by omega⟩
    let slot := j.val % 7
    if slot = 0 then (signedRound6 h seed d ri).guard.2.2
    else ((signedRound6 h seed d ri).edges ⟨slot - 1, by omega⟩).2.2
  else
    let slot := j.val - 49
    if slot = 0 then (signedRound5 h seed d).guard.2.2
    else ((signedRound5 h seed d).edges ⟨slot - 1, by omega⟩).2.2

/-- `bgsChainTrit` matches `Spec.sigChainTrit` on the first 55 BGS chains. -/
theorem bgsChainTrit_eq_sigChainTrit (h : Hash) (seed : Node) (d : HMsgDecoded) (sig : Spec.Sig)
    (h6 : sig.bgs6 = signedRound6 h seed d) (h5 : sig.bgs7 = signedRound5 h seed d)
    (j : Fin 55) :
    bgsChainTrit h seed d j = Spec.sigChainTrit sig ⟨j.val, by omega⟩ := by
  unfold bgsChainTrit Spec.sigChainTrit
  by_cases hj : j.val < 49
  · simp only [hj, ↓reduceDIte, h6]
  · have hj55 : j.val < 55 := j.isLt
    simp only [hj, hj55, ↓reduceDIte, h5]

/-- Recover all 55 BGS chain trits from `BgsRoundStored` across all 8 rounds. -/
theorem bgsTrits_of_roundsStored (h : Hash) (seed : Node) (d : HMsgDecoded) (s : MachineState)
    (hs : ∀ ri : Fin 8, BgsRoundStored h seed d ri s) (j : Fin 55) :
    MemTrit s j.val (bgsChainTrit h seed d j) := by
  unfold bgsChainTrit
  by_cases hj : j.val < 49
  · rw [dif_pos hj]
    let ri : Fin 7 := ⟨j.val / 7, by omega⟩
    have hst := hs (widenRound ri)
    by_cases hs0 : j.val % 7 = 0
    · rw [if_pos hs0]
      have hidx : 7 * (widenRound ri).val = j.val := by simp [widenRound, ri]; omega
      have hg := congrArg (fun n : Node129 => n.2.2) (round6Guard h seed d ri)
      rw [← hg, ← hidx]
      exact hst.guardTrit
    · rw [if_neg hs0]
      let k : Fin 6 := ⟨j.val % 7 - 1, by omega⟩
      have hD : Spec.bgsDepth (widenRound ri).val = 6 := by
        have : ri.val ≠ 7 := by omega
        simp [widenRound, Spec.bgsDepth, this]
      have hlt : 5 - k.val < Spec.bgsDepth (widenRound ri).val := by rw [hD]; omega
      have hidx : 7 * (widenRound ri).val + (Spec.bgsDepth (widenRound ri).val - (5 - k.val)) = j.val := by
        rw [hD]; simp [widenRound, ri, k]; omega
      have he := congrArg (fun n : Node129 => n.2.2) (round6Edge h seed d ri k)
      rw [← he, ← hidx]
      exact hst.edgeTrits (5 - k.val) hlt
  · rw [dif_neg hj]
    have hj55 : j.val < 55 := j.isLt
    have hst := hs 7
    by_cases hs0 : j.val - 49 = 0
    · rw [if_pos hs0]
      have hidx : 7 * (7 : Fin 8).val = j.val := by change 49 = j.val; omega
      have hg := congrArg (fun n : Node129 => n.2.2) (round5Guard h seed d)
      rw [← hg, ← hidx]
      exact hst.guardTrit
    · rw [if_neg hs0]
      let k : Fin 5 := ⟨j.val - 49 - 1, by omega⟩
      have hD : Spec.bgsDepth (7 : Fin 8).val = 5 := rfl
      have hlt : 4 - k.val < Spec.bgsDepth (7 : Fin 8).val := by rw [hD]; omega
      have hidx : 7 * (7 : Fin 8).val + (Spec.bgsDepth (7 : Fin 8).val - (4 - k.val)) = j.val := by
        rw [hD]; change 49 + (5 - (4 - (j.val - 49 - 1))) = j.val; omega
      have he := congrArg (fun n : Node129 => n.2.2) (round5Edge h seed d k)
      rw [← he, ← hidx]
      exact hst.edgeTrits (4 - k.val) hlt

end ShrincsGolfCandidate.V3.SignBgsSignature
