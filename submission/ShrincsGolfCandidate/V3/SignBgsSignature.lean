import ShrincsGolfCandidate.V3.SignBgsRefinement

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsSignature
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests SignBgsRefinement R2aSigner
open R2a.BgsCode

def roundExponent (d : HMsgDecoded) (ri : Fin 8) (i : Nat) : Nat :=
  if hr : ri.val < 7 then
    if hi : i < 7 then unrankCw6 (d.cws6 ⟨ri.val, hr⟩) ⟨i, hi⟩ else 0
  else
    if hi : i < 6 then unrankCw5 d.cw7 ⟨i, hi⟩ else 0

theorem roundExponent_le (d : HMsgDecoded) (ri : Fin 8) (i : Nat)
    (hi : i ≤ R2a.Spec.bgsDepth ri.val) : roundExponent d ri i ≤ R2a.Spec.bgsCAt ri.val i := by
  by_cases hr : ri.val = 7
  · have hh : ¬ ri.val < 7 := by omega
    have hi' : i < 6 := by simp [R2a.Spec.bgsDepth, hr] at hi; omega
    simpa only [roundExponent, dif_neg hh, dif_pos hi', R2a.Spec.bgsCAt, if_pos hr] using unrankCw5_bounds d.cw7 ⟨i, hi'⟩
  · have hh : ri.val < 7 := by have := ri.isLt; omega
    have hi' : i < 7 := by simp [R2a.Spec.bgsDepth, hr] at hi; omega
    simpa only [roundExponent, dif_pos hh, dif_pos hi', R2a.Spec.bgsCAt, if_neg hr] using
      unrankCw6_bounds (d.cws6 ⟨ri.val, hh⟩) ⟨i, hi'⟩

def roundOwnerCount (ri : Fin 8) : Nat := if ri.val = 0 then 16 else 64

abbrev roundSigBase (ri : Fin 8) : Nat := 0xd0 + 112 * ri.val

def roundGuard (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) : Node129 :=
  bgsSavedGuard h seed (BitVec.ofNat 64 d.treeIdx.val) ri.val (targetOwner d ri) (d.leafAt ri) (roundExponent d ri)

def roundEdge (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) : Nat → Node129 :=
  let tree := BitVec.ofNat 64 d.treeIdx.val
  bgsSavedEdge h seed tree ri.val (targetOwner d ri) (d.leafAt ri) (R2a.Spec.bgsNextRootsF h seed tree ri.val) (roundExponent d ri)

def roundMask (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) (acc : Word) : Word :=
  edgeMask ri.val (roundEdge h seed d ri) (R2a.Spec.bgsDepth ri.val) (guardTop acc ri.val (roundGuard h seed d ri))

structure BgsRoundStored (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  guard : MemNode s (roundSigBase ri) (node129To128 (roundGuard h seed d ri))
  edges : ∀ j < R2a.Spec.bgsDepth ri.val, MemNode s (bgsEdgeDst (roundSigBase ri) ri.val j) (node129To128 (roundEdge h seed d ri j))

def bgsRoundsMask (h : Hash) (seed : Node) (d : HMsgDecoded) : (i : Nat) → i < 8 → Word → Word
  | 0, hi, acc => roundMask h seed d ⟨0, hi⟩ acc
  | i + 1, hi, acc => bgsRoundsMask h seed d i (by omega) (roundMask h seed d ⟨i + 1, hi⟩ acc)

def signedRound6 (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 7) : R2a.Spec.BgsRound6Sig :=
  let ow := if h0 : ri.val = 0 then d.uIdx.val else (d.leaves6 ⟨ri.val - 1, by omega⟩).val
  R2a.Spec.bgsSignRound6F h seed (BitVec.ofNat 64 d.treeIdx.val) ri ow (d.leaves6 ri).val (d.cws6 ri)

def signedRound5 (h : Hash) (seed : Node) (d : HMsgDecoded) : R2a.Spec.BgsRound5Sig :=
  R2a.Spec.bgsSignRound5F h seed (BitVec.ofNat 64 d.treeIdx.val) (d.leaves6 ⟨6, by decide⟩).val d.leaf7.val d.cw7

def widenRound (r : Fin 7) : Fin 8 := ⟨r.val, r.isLt.trans (by decide)⟩

theorem round6Guard (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) :
    roundGuard h seed d (widenRound r) = (signedRound6 h seed d r).guard := by
  have hn := r.isLt
  have hr : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  unfold roundGuard bgsSavedGuard signedRound6 R2a.Spec.bgsSignRound6F roundExponent widenRound
  simp only [R2a.Spec.bgsDepth, R2a.Spec.bgsCAt, if_neg hr, dif_pos hn, Fin.val_mk, R2a.BgsCode.bgsC6,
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
  unfold roundEdge bgsSavedEdge signedRound6 R2a.Spec.bgsSignRound6F roundExponent edgeSibling widenRound
  simp only [R2a.Spec.bgsDepth, R2a.Spec.bgsCAt, if_neg hr, dif_pos hn, dif_pos hj, Fin.val_mk,
    HMsgDecoded.leafAt, targetOwner, dif_pos hprev, Nat.reduceSub]

theorem round5Edge (h : Hash) (seed : Node) (d : HMsgDecoded) (j : Fin 5) :
    roundEdge h seed d 7 (4 - j.val) = (signedRound5 h seed d).edges j := by
  have hj : 4 - j.val < 6 := by omega
  unfold roundEdge bgsSavedEdge signedRound5 R2a.Spec.bgsSignRound5F roundExponent edgeSibling
  simp only [R2a.Spec.bgsDepth, R2a.Spec.bgsCAt, HMsgDecoded.leafAt, targetOwner,
    dif_pos hj]
  rfl

private theorem shiftedTop_bit (b : BitVec 1) (p i : Nat) (hi : i < 64) :
    (topBit64 b <<< p).getLsbD i = if p = i then b.getLsbD 0 else false := by
  have hw : topBit64 b = b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [topBit64, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [hw, BitVec.getLsbD_shiftLeft]
  by_cases he : p = i
  · subst p
    simp [hi]
  · by_cases hb : i < p
    · simp [hb, he]
    · have hge : 1 ≤ i - p := by omega
      simp [hi, hb, he, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge b _ hge]

private theorem packBits_getLsbD {k : Nat} (f : Fin k → BitVec 1) (i : Nat) :
    (R2a.Spec.packBits k f).getLsbD i = if hi : i < k then (f ⟨i, hi⟩).getLsbD 0 else false := by
  by_cases hi : i < k
  · have hh := congrArg (fun b : BitVec 1 => b.getLsbD 0) (R2a.Spec.extractBit_packBits f ⟨i, hi⟩)
    simpa only [BitVec.getLsbD_extractLsb', Fin.val_mk, Nat.zero_lt_one, decide_true, Bool.true_and,
      Nat.add_zero, dif_pos hi] using hh
  · rw [dif_neg hi]
    exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi)

private theorem roundMask_bit (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 8) (acc : Word) (i : Nat)
    (hi : i < 64) :
    (roundMask h seed d r acc).getLsbD i =
      (acc.getLsbD i || if i = 7 * r.val then (roundGuard h seed d r).2.2.getLsbD 0
        else if 7 * r.val < i ∧ i ≤ 7 * r.val + R2a.Spec.bgsDepth r.val then
          (roundEdge h seed d r (7 * r.val + R2a.Spec.bgsDepth r.val - i)).2.2.getLsbD 0 else false) := by
  let base := 7 * r.val
  let depth := R2a.Spec.bgsDepth r.val
  let edges := roundEdge h seed d r
  have hm (n : Nat) (hn : n ≤ depth) (a : Word) :
      (edgeMask r.val edges n a).getLsbD i =
        (a.getLsbD i || if base + depth - n < i ∧ i ≤ base + depth then
          (edges (base + depth - i)).2.2.getLsbD 0 else false) := by
    induction n generalizing a with
    | zero => simp [edgeMask]
    | succ n ih =>
      rw [edgeMask, ih (by omega), edgeTop, BitVec.getLsbD_or, shiftedTop_bit _ _ _ hi]
      change ((a.getLsbD i || if base + (depth - n) = i then _ else false) ||
        (if base + depth - n < i ∧ i ≤ base + depth then _ else false)) = _
      by_cases hh : base + depth - n = i
      · have hb : base + (depth - n) = i := by omega
        have hc : ¬ (base + depth - n < i ∧ i ≤ base + depth) := by omega
        have hd : base + depth - (n + 1) < i ∧ i ≤ base + depth := by omega
        have he : base + depth - i = n := by omega
        simp only [hb, if_true, if_neg hc, if_pos hd, he, Bool.or_false]
      · have hb : base + (depth - n) ≠ i := by omega
        have he : (base + depth - n < i ∧ i ≤ base + depth) ↔
            (base + depth - (n + 1) < i ∧ i ≤ base + depth) := by omega
        simp only [if_neg hb, Bool.or_false, he]
  change (edgeMask r.val edges depth (guardTop acc r.val (roundGuard h seed d r))).getLsbD i = _
  rw [hm depth le_rfl, guardTop, BitVec.getLsbD_or, shiftedTop_bit _ _ _ hi]
  have hb : base + depth - depth = base := by omega
  rw [hb]
  change ((acc.getLsbD i || if base = i then _ else false) || _) = _
  by_cases he : i = base
  · subst i
    simp only [base, depth, Nat.lt_irrefl, false_and, if_false, if_true, Bool.or_false]
  · simp only [if_neg he, if_neg (Ne.symm he), Bool.or_false, base, depth, edges]

private def roundTopBit (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 8) (i : Nat) : Bool :=
  if i = 7 * r.val then (roundGuard h seed d r).2.2.getLsbD 0
  else if 7 * r.val < i ∧ i ≤ 7 * r.val + R2a.Spec.bgsDepth r.val then
    (roundEdge h seed d r (7 * r.val + R2a.Spec.bgsDepth r.val - i)).2.2.getLsbD 0 else false

theorem roundsMask_bit (h : Hash) (seed : Node) (d : HMsgDecoded) (i : Nat) (hi : i < 64) :
    ∀ n (hn : n < 8) (acc : Word), (bgsRoundsMask h seed d n hn acc).getLsbD i =
      (acc.getLsbD i || if hri : i / 7 ≤ n then roundTopBit h seed d ⟨i / 7, by omega⟩ i else false) := by
  have off (r : Fin 8) (hoff : i / 7 ≠ r.val) : roundTopBit h seed d r i = false := by
    have hd := bgsDepth_le r.val
    have h1 : i ≠ 7 * r.val := by omega
    have h2 : ¬ (7 * r.val < i ∧ i ≤ 7 * r.val + R2a.Spec.bgsDepth r.val) := by omega
    simp only [roundTopBit, if_neg h1, if_neg h2]
  intro n
  induction n with
  | zero =>
    intro hn acc
    rw [bgsRoundsMask, roundMask_bit _ _ _ _ _ _ hi]
    change (acc.getLsbD i || roundTopBit h seed d ⟨0, hn⟩ i) = _
    by_cases he : i / 7 = 0
    · rw [dif_pos (Nat.le_of_eq he)]
      exact congrArg (fun r : Fin 8 => acc.getLsbD i || roundTopBit h seed d r i) (Fin.ext he.symm)
    · rw [dif_neg (by omega : ¬ i / 7 ≤ 0), off ⟨0, hn⟩ he]
  | succ n ih =>
    intro hn acc
    rw [bgsRoundsMask, ih _ _, roundMask_bit _ _ _ _ _ _ hi]
    change ((acc.getLsbD i || roundTopBit h seed d ⟨n + 1, hn⟩ i) || _) = _
    by_cases he : i / 7 = n + 1
    · rw [dif_pos (Nat.le_of_eq he), dif_neg (by omega : ¬ i / 7 ≤ n), Bool.or_false]
      exact congrArg (fun r : Fin 8 => acc.getLsbD i || roundTopBit h seed d r i) (Fin.ext he.symm)
    · rw [off ⟨n + 1, hn⟩ he, Bool.or_false]
      have hiff : i / 7 ≤ n ↔ i / 7 ≤ n + 1 := by omega
      simp only [hiff]

/-- The 55 BGS chain-top bits of a signature in the order of the machine mask at `0x2408` (bit `7 r + k`: round
`r`, `k = 0` the guard, `k = 1 + j` edge `j`); B1's `sigFtsTop` on `R2a.Spec.Sig`. -/
def bgsTopBits (s : R2a.Spec.Sig) : BitVec 55 :=
  R2a.Spec.packBits 55 fun i =>
    if h49 : i.val < 49 then
      let ri : Fin 7 := ⟨i.val / 7, by omega⟩
      let slot := i.val % 7
      if slot = 0 then (s.bgs6 ri).guard.2.2
      else ((s.bgs6 ri).edges ⟨slot - 1, by omega⟩).2.2
    else
      let slot := i.val - 49
      if slot = 0 then s.bgs7.guard.2.2
      else (s.bgs7.edges ⟨slot - 1, by omega⟩).2.2

/-- Relate the accumulated 129th bits to the specification's packed BGS chain-top mask. -/
theorem bgsRoundsMask_encode (h : Hash) (seed : Node) (d : HMsgDecoded) (sig : R2a.Spec.Sig)
    (h6 : sig.bgs6 = signedRound6 h seed d) (h5 : sig.bgs7 = signedRound5 h seed d) :
    bgsRoundsMask h seed d 7 (by decide) 0 = (bgsTopBits sig).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundsMask_bit _ _ _ _ hi, BitVec.getLsbD_setWidth, bgsTopBits, packBits_getLsbD]
  have hz : (0 : Word).getLsbD i = false := by
    change (BitVec.ofNat 64 0).getLsbD i = false
    simp only [BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false]
  simp only [hz, Bool.false_or, hi, decide_true, Bool.true_and, h6, h5]
  by_cases hb : i < 49
  · let r : Fin 7 := ⟨i / 7, by omega⟩
    have hlim : i < 55 := by omega
    have hri : i / 7 ≤ 7 := by omega
    have hD : R2a.Spec.bgsDepth (i / 7) = 6 := by
      have hh : i / 7 ≠ 7 := by omega
      simp only [R2a.Spec.bgsDepth, if_neg hh]
    rw [dif_pos hlim, dif_pos hri]
    simp only [dif_pos hb, roundTopBit]
    by_cases he : i % 7 = 0
    · have hh : i = 7 * (i / 7) := by omega
      rw [if_pos he, if_pos hh]
      exact congrArg (fun n : Node129 => n.2.2.getLsbD 0) (round6Guard h seed d r)
    · have hh : i ≠ 7 * (i / 7) := by omega
      have hh' : 7 * (i / 7) < i ∧ i ≤ 7 * (i / 7) + R2a.Spec.bgsDepth (i / 7) := by omega
      rw [if_neg he, if_neg hh, if_pos hh']
      have hj : i % 7 - 1 < 6 := by omega
      have hn : 7 * (i / 7) + R2a.Spec.bgsDepth (i / 7) - i = 5 - (i % 7 - 1) := by omega
      rw [hn]
      exact congrArg (fun n : Node129 => n.2.2.getLsbD 0) (round6Edge h seed d r ⟨i % 7 - 1, hj⟩)
  · by_cases hlim : i < 55
    · have hri : i / 7 ≤ 7 := by omega
      rw [dif_pos hlim, dif_pos hri]
      have hd : i / 7 = 7 := by omega
      simp only [dif_neg hb, roundTopBit, hd, Nat.reduceMul]
      by_cases he : i - 49 = 0
      · have hh : i = 49 := by omega
        rw [if_pos he, if_pos hh]
        exact congrArg (fun n : Node129 => n.2.2.getLsbD 0) (round5Guard h seed d)
      · have hh : i ≠ 49 := by omega
        have hD : R2a.Spec.bgsDepth 7 = 5 := rfl
        have hh' : 49 < i ∧ i ≤ 49 + R2a.Spec.bgsDepth 7 := by omega
        rw [if_neg he, if_neg hh, if_pos hh']
        have hj : i - 49 - 1 < 5 := by omega
        have hn : 49 + R2a.Spec.bgsDepth 7 - i = 4 - (i - 49 - 1) := by omega
        rw [hn]
        exact congrArg (fun n : Node129 => n.2.2.getLsbD 0) (round5Edge h seed d ⟨i - 49 - 1, hj⟩)
    · rw [dif_neg hlim]
      by_cases hr : i / 7 ≤ 7
      · rw [dif_pos hr]
        have hd : i / 7 = 7 := by omega
        have hD : R2a.Spec.bgsDepth 7 = 5 := rfl
        simp only [roundTopBit, hd, Nat.reduceMul, if_neg (by omega : i ≠ 49),
          if_neg (by omega : ¬ (49 < i ∧ i ≤ 49 + R2a.Spec.bgsDepth 7))]
      · rw [dif_neg hr]

end ShrincsGolfCandidate.V3.SignBgsSignature
