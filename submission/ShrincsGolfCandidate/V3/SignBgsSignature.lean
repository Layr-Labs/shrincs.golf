import ShrincsGolfCandidate.V3.SignBgsRefinement

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsSignature
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode SignBgsLeaves SignBgsRefinement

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

def roundMask (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) (acc : Word) : Word :=
  (ownerMaskPos ri.val (roundExponent d ri) (roundGuard h seed d ri) (roundEdge h seed d ri) acc (5 * ri.val)).1

structure BgsRoundStored (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  guard : MemNode s (roundSigBase ri) (node129To128 (roundGuard h seed d ri))
  edges : ∀ j < Spec.bgsDepth ri.val, MemNode s (bgsEdgeDst (roundSigBase ri) ri.val j) (node129To128 (roundEdge h seed d ri j))

def bgsRoundsMask (h : Hash) (seed : Node) (d : HMsgDecoded) : (i : Nat) → i < 8 → Word → Word
  | 0, hi, acc => roundMask h seed d ⟨0, hi⟩ acc
  | i + 1, hi, acc => bgsRoundsMask h seed d i (by omega) (roundMask h seed d ⟨i + 1, hi⟩ acc)

def signedRound6 (h : Hash) (seed : Node) (d : HMsgDecoded) (ri : Fin 7) : Spec.BgsRound6Sig :=
  let ow := if h0 : ri.val = 0 then d.uIdx.val else (d.leaves6 ⟨ri.val - 1, by omega⟩).val
  Spec.bgsSignRound6F h seed (BitVec.ofNat 64 d.treeIdx.val) ri ow (d.leaves6 ri).val (d.cws6 ri)

def signedRound5 (h : Hash) (seed : Node) (d : HMsgDecoded) : Spec.BgsRound5Sig :=
  Spec.bgsSignRound5F h seed (BitVec.ofNat 64 d.treeIdx.val) (d.leaves6 ⟨6, by decide⟩).val d.leaf7.val d.cw7

def widenRound (r : Fin 7) : Fin 8 := ⟨r.val, r.isLt.trans (by decide)⟩

theorem round6Guard (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) :
    node129To128 (roundGuard h seed d (widenRound r)) = (signedRound6 h seed d r).guard := by
  have hn := r.isLt
  have hr : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  unfold roundGuard bgsSavedGuard signedRound6 Spec.bgsSignRound6F roundExponent widenRound
  simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hr, dif_pos hn, Fin.val_mk, BgsCode.bgsC6,
    HMsgDecoded.leafAt, targetOwner, dif_pos hprev, dif_pos (by decide : 6 < 7)]

theorem round5Guard (h : Hash) (seed : Node) (d : HMsgDecoded) :
    node129To128 (roundGuard h seed d 7) = (signedRound5 h seed d).guard := by
  rfl

theorem round6Edge (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) (j : Fin 6) :
    node129To128 (roundEdge h seed d (widenRound r) (5 - j.val)) = (signedRound6 h seed d r).edges j := by
  have hn := r.isLt
  have hr : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  have hj : 5 - j.val < 7 := by omega
  have h5 : 5 - (5 - j.val) = j.val := by have := j.isLt; omega
  unfold roundEdge bgsSavedEdge signedRound6 Spec.bgsSignRound6F roundExponent edgeSibling widenRound
  simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hr, dif_pos hn, dif_pos hj, Fin.val_mk,
    HMsgDecoded.leafAt, targetOwner, dif_pos hprev, Nat.reduceSub, h5]

theorem round5Edge (h : Hash) (seed : Node) (d : HMsgDecoded) (j : Fin 5) :
    node129To128 (roundEdge h seed d 7 (4 - j.val)) = (signedRound5 h seed d).edges j := by
  have hj : 4 - j.val < 6 := by omega
  have h4 : 4 - (4 - j.val) = j.val := by have := j.isLt; omega
  unfold roundEdge bgsSavedEdge signedRound5 Spec.bgsSignRound5F roundExponent edgeSibling
  simp only [Spec.bgsDepth, Spec.bgsCAt, HMsgDecoded.leafAt, targetOwner, dif_pos hj,
    show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte,
    show (7 : Nat) ≠ 0 by decide, show (7 : Nat) - 1 < 7 by decide, Nat.reduceSub, h4]

/-! ### Equivalence of Sequential Wide-Bit Packing and `Spec.packWideBits` -/

def packWideFold {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) :
    (k : Nat) → k ≤ n → Word × Nat → Word × Nat
  | 0, _, st => st
  | k + 1, hk, st =>
      let prev := packWideFold isWide bits k (by omega) st
      let i : Fin n := ⟨k, hk⟩
      (writeWideBit prev.1 prev.2 (isWide i) (0, 0, bits i), nextWidePos prev.2 (isWide i))

private def widePrefix {n : Nat} (isWide : Fin n → Bool) (k : Nat) : Nat :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), if isWide j then 1 else 0

private def wideSumPrefix {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) (k : Nat) : Nat :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
    if isWide j then (bits j).toNat * 2 ^ Spec.wideRank isWide j else 0

private theorem filter_lt_succ {n : Nat} (k : Nat) (hk : k < n) :
    Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

private theorem not_mem_filter_lt {n : Nat} (k : Nat) (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by
  simp

private theorem widePrefix_succ {n : Nat} (isWide : Fin n → Bool) (k : Nat) (hk : k < n) :
    widePrefix isWide (k + 1) = widePrefix isWide k + if isWide ⟨k, hk⟩ then 1 else 0 := by
  unfold widePrefix
  rw [filter_lt_succ k hk, Finset.sum_insert (not_mem_filter_lt k hk), Nat.add_comm]

private theorem widePrefix_le_total {n : Nat} (isWide : Fin n → Bool) (k : Nat) :
    widePrefix isWide k ≤ Spec.wideTotal isWide := by
  unfold widePrefix Spec.wideTotal
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem wideSumPrefix_lt {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) :
    ∀ k, k ≤ n → wideSumPrefix isWide bits k < 2 ^ widePrefix isWide k := by
  intro k
  induction k with
  | zero =>
    intro _; unfold wideSumPrefix widePrefix; simp
  | succ k ih =>
    intro hk
    have hklt : k < n := by omega
    unfold wideSumPrefix
    rw [filter_lt_succ k hklt, Finset.sum_insert (not_mem_filter_lt k hklt), widePrefix_succ isWide k hklt]
    have hprev := ih (by omega)
    have hrank : Spec.wideRank isWide ⟨k, hklt⟩ = widePrefix isWide k := rfl
    rw [hrank]
    by_cases hw : isWide ⟨k, hklt⟩ = true
    · rw [if_pos hw, if_pos hw, Nat.pow_succ]
      have hb : (bits ⟨k, hklt⟩).toNat ≤ 1 := Nat.lt_succ_iff.mp (bits ⟨k, hklt⟩).isLt
      have hmul : (bits ⟨k, hklt⟩).toNat * 2 ^ widePrefix isWide k ≤ 2 ^ widePrefix isWide k := by
        simpa using Nat.mul_le_mul_right (2 ^ widePrefix isWide k) hb
      unfold wideSumPrefix at hprev
      omega
    · rw [if_neg hw, if_neg hw, Nat.zero_add, Nat.add_zero]
      exact hprev

private theorem shift_or_shift (x y : Word) (a b : Nat) :
    (x <<< a) ||| ((y <<< b) <<< a) = (x ||| (y <<< b)) <<< a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < a
  · simp [h]
  · simp [h]

private theorem shift_shift (y : Word) (a b : Nat) :
    (y <<< b) <<< a = y <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < a
  · have h2 : i < a + b := by omega
    simp [h1, h2]
  · by_cases h2 : i - a < b
    · have h3 : i < a + b := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (i < a + b) := by omega
      have hsub : i - a - b = i - (a + b) := by omega
      simp [h1, h2, h3, hsub, show i - a < 64 by omega]

private theorem packWideFold_eq {n cap : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1)
    (hcap : Spec.wideTotal isWide ≤ cap) (hcap64 : cap ≤ 64) (acc : Word) (base : Nat) :
    ∀ k (hk : k ≤ n),
      packWideFold isWide bits k hk (acc, base) =
        (acc ||| (BitVec.ofNat 64 (wideSumPrefix isWide bits k) <<< base), base + widePrefix isWide k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hs : wideSumPrefix isWide bits 0 = 0 := by unfold wideSumPrefix; simp
    have hp : widePrefix isWide 0 = 0 := by unfold widePrefix; simp
    simp [packWideFold, hs, hp]
  | succ k ih =>
    intro hk
    have hklt : k < n := by omega
    unfold packWideFold
    rw [ih (by omega)]
    dsimp only
    rw [widePrefix_succ isWide k hklt]
    unfold wideSumPrefix
    rw [filter_lt_succ k hklt, Finset.sum_insert (not_mem_filter_lt k hklt)]
    have hrank : Spec.wideRank isWide ⟨k, hklt⟩ = widePrefix isWide k := rfl
    rw [hrank]
    by_cases hw : isWide ⟨k, hklt⟩ = true
    · rw [if_pos hw, if_pos hw]
      unfold writeWideBit nextWidePos
      rw [if_pos hw, if_pos hw]
      refine Prod.ext ?_ (by omega)
      have hlt := wideSumPrefix_lt isWide bits k (by omega)
      have htot : widePrefix isWide k + 1 ≤ 64 := by
        have h1 : widePrefix isWide (k + 1) ≤ Spec.wideTotal isWide := widePrefix_le_total isWide (k + 1)
        rw [widePrefix_succ isWide k hklt, if_pos hw] at h1
        omega
      have hfit : wideSumPrefix isWide bits k + (bits ⟨k, hklt⟩).toNat * 2 ^ widePrefix isWide k < 2 ^ 64 := by
        have hb : (bits ⟨k, hklt⟩).toNat ≤ 1 := Nat.lt_succ_iff.mp (bits ⟨k, hklt⟩).isLt
        have hmul : (bits ⟨k, hklt⟩).toNat * 2 ^ widePrefix isWide k ≤ 2 ^ widePrefix isWide k := by
          simpa using Nat.mul_le_mul_right (2 ^ widePrefix isWide k) hb
        have hpow : 2 ^ (widePrefix isWide k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) htot
        rw [Nat.pow_succ] at hpow
        omega
      have hstep := word_or_shift (wideSumPrefix isWide bits k) (bits ⟨k, hklt⟩).toNat (widePrefix isWide k) hlt hfit
      unfold wideSumPrefix at hstep
      have htop : topBit64 (bits ⟨k, hklt⟩) = BitVec.ofNat 64 (bits ⟨k, hklt⟩).toNat := rfl
      rw [htop, BitVec.or_assoc, ← shift_shift, shift_or_shift, hstep, Nat.add_comm]
    · rw [if_neg hw, if_neg hw]
      unfold writeWideBit nextWidePos
      rw [if_neg hw, if_neg hw, Nat.zero_add, Nat.add_zero]

theorem packWideFold_full {n cap : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1)
    (hcap : Spec.wideTotal isWide ≤ cap) (hcap64 : cap ≤ 64) (acc : Word) (base : Nat) :
    (packWideFold isWide bits n le_rfl (acc, base)).1 =
      acc ||| ((Spec.packWideBits cap isWide bits).setWidth 64 <<< base) := by
  rw [packWideFold_eq isWide bits hcap hcap64 acc base n le_rfl]
  dsimp only
  have hsum : wideSumPrefix isWide bits n = (Spec.packWideBits cap isWide bits).toNat := by
    rw [Spec.packWideBits_toNat isWide bits hcap]
    unfold wideSumPrefix
    have hall : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hall]
  rw [hsum]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem roundMask_eq6 (h : Hash) (seed : Node) (d : HMsgDecoded) (r : Fin 7) (acc : Word) :
    roundMask h seed d (widenRound r) acc =
      acc ||| ((signedRound6 h seed d r).hi.setWidth 64 <<< (5 * r.val)) := by
  have hr : r.val < 7 := r.isLt
  have hne : r.val ≠ 7 := by omega
  have hprev : r.val - 1 < 7 := by omega
  let cw := d.cws6 r
  let g129 := roundGuard h seed d (widenRound r)
  let e129 := roundEdge h seed d (widenRound r)
  let slotBits : Fin 7 → BitVec 1
    | ⟨0, _⟩ => g129.2.2
    | ⟨k + 1, _⟩ => (e129 (5 - k)).2.2
  have hhi : (signedRound6 h seed d r).hi = Spec.packWideBits 5 (Spec.bgs6SlotWide cw) slotBits := by
    unfold signedRound6 Spec.bgsSignRound6F
    dsimp only
    congr 1
    funext k
    fin_cases k
    · change (Spec.bgsGuardChainF _ _ _ _ _ _ _ _).2.2 = g129.2.2
      unfold g129 roundGuard bgsSavedGuard roundExponent widenRound
      simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hne, dif_pos hr, Fin.val_mk, BgsCode.bgsC6,
        HMsgDecoded.leafAt, targetOwner, dif_pos hprev, dif_pos (by decide : 6 < 7)]
    all_goals
      change (Spec.bgsEdgeChainF _ _ _ _ _ _ _ _ _).2.2 = (e129 _).2.2
      unfold e129 roundEdge bgsSavedEdge roundExponent edgeSibling widenRound
      simp only [Spec.bgsDepth, Spec.bgsCAt, if_neg hne, dif_pos hr, Fin.val_mk,
        HMsgDecoded.leafAt, targetOwner, dif_pos hprev, Nat.reduceSub,
        dif_pos (by decide : 5 < 7), dif_pos (by decide : 4 < 7), dif_pos (by decide : 3 < 7),
        dif_pos (by decide : 2 < 7), dif_pos (by decide : 1 < 7), dif_pos (by decide : 0 < 7)]
  rw [hhi, ← packWideFold_full (Spec.bgs6SlotWide cw) slotBits (Spec.wideTotal_bgs6SlotWide cw) (by decide) acc (5 * r.val)]
  unfold roundMask ownerMaskPos widenRound
  have hD : Spec.bgsDepth r.val = 6 := if_neg hne
  simp only [Fin.val_mk, hD]
  simp only [edgeMaskPos, packWideFold, Spec.bgs6SlotWide, BgsCode.stepWide, roundExponent, Spec.bgsCAt,
    if_neg hne, dif_pos hr, BgsCode.bgsC6,
    dif_pos (by decide : 6 < 7), dif_pos (by decide : 5 < 7), dif_pos (by decide : 4 < 7),
    dif_pos (by decide : 3 < 7), dif_pos (by decide : 2 < 7), dif_pos (by decide : 1 < 7),
    dif_pos (by decide : 0 < 7), Fin.val_mk]
  rfl

set_option maxHeartbeats 800000 in
private theorem roundMask_eq5 (h : Hash) (seed : Node) (d : HMsgDecoded) (acc : Word) :
    roundMask h seed d 7 acc =
      acc ||| ((signedRound5 h seed d).hi.setWidth 64 <<< 35) := by
  let cw := d.cw7
  let g129 := roundGuard h seed d 7
  let e129 := roundEdge h seed d 7
  let slotBits : Fin 6 → BitVec 1
    | ⟨0, _⟩ => g129.2.2
    | ⟨k + 1, _⟩ => (e129 (4 - k)).2.2
  have hhi : (signedRound5 h seed d).hi = Spec.packWideBits 4 (Spec.bgs5SlotWide cw) slotBits := by
    unfold signedRound5 Spec.bgsSignRound5F
    dsimp only
    congr 1
    funext k
    fin_cases k
    · rfl
    all_goals
      change (Spec.bgsEdgeChainF _ _ _ _ _ _ _ _ _).2.2 = (e129 _).2.2
      unfold e129 roundEdge bgsSavedEdge roundExponent edgeSibling
      simp only [Spec.bgsDepth, Spec.bgsCAt, HMsgDecoded.leafAt, targetOwner,
        show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte,
        show (7 : Nat) ≠ 0 by decide, show (7 : Nat) - 1 < 7 by decide, Nat.reduceSub,
        dif_pos (by decide : 4 < 6), dif_pos (by decide : 3 < 6), dif_pos (by decide : 2 < 6),
        dif_pos (by decide : 1 < 6), dif_pos (by decide : 0 < 6)]
  rw [hhi, ← packWideFold_full (Spec.bgs5SlotWide cw) slotBits (Spec.wideTotal_bgs5SlotWide cw) (by decide) acc 35]
  unfold roundMask ownerMaskPos
  change (edgeMaskPos 7 (roundExponent d 7) (roundEdge h seed d 7) 5
      (writeWideBit acc 35 (decide ((Spec.bgsCAt 7 5 - roundExponent d 7 5) % 2 = 1)) (roundGuard h seed d 7),
       nextWidePos 35 (decide ((Spec.bgsCAt 7 5 - roundExponent d 7 5) % 2 = 1)))).1 = _
  simp only [edgeMaskPos, packWideFold, Spec.bgs5SlotWide, BgsCode.stepWide, roundExponent, Spec.bgsCAt,
    BgsCode.bgsC5, show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte,
    dif_pos (by decide : 5 < 6), dif_pos (by decide : 4 < 6), dif_pos (by decide : 3 < 6),
    dif_pos (by decide : 2 < 6), dif_pos (by decide : 1 < 6), dif_pos (by decide : 0 < 6),
    g129, e129, slotBits, cw, Nat.reduceSub]
  rfl

/-- Relate the accumulated dense wide bits in `0x2408` to `Spec.sigFtsTop`. -/
theorem bgsRoundsMask_encode (h : Hash) (seed : Node) (d : HMsgDecoded) (sig : Spec.Sig)
    (h6 : sig.bgs6 = signedRound6 h seed d) (h5 : sig.bgs7 = signedRound5 h seed d) :
    bgsRoundsMask h seed d 7 (by decide) 0 = (Spec.sigFtsTop sig).setWidth 64 := by
  unfold bgsRoundsMask
  change roundMask h seed d (widenRound 0) (roundMask h seed d (widenRound 1)
    (roundMask h seed d (widenRound 2) (roundMask h seed d (widenRound 3)
      (roundMask h seed d (widenRound 4) (roundMask h seed d (widenRound 5)
        (roundMask h seed d (widenRound 6) (roundMask h seed d 7 0))))))) = _
  rw [roundMask_eq5, roundMask_eq6, roundMask_eq6, roundMask_eq6, roundMask_eq6,
    roundMask_eq6, roundMask_eq6, roundMask_eq6]
  unfold Spec.sigFtsTop
  rw [h6, h5]
  change (((((((0#64 ||| (signedRound5 h seed d).hi.setWidth 64 <<< 35) |||
      (signedRound6 h seed d 6).hi.setWidth 64 <<< 30) |||
      (signedRound6 h seed d 5).hi.setWidth 64 <<< 25) |||
      (signedRound6 h seed d 4).hi.setWidth 64 <<< 20) |||
      (signedRound6 h seed d 3).hi.setWidth 64 <<< 15) |||
      (signedRound6 h seed d 2).hi.setWidth 64 <<< 10) |||
      (signedRound6 h seed d 1).hi.setWidth 64 <<< 5) |||
      (signedRound6 h seed d 0).hi.setWidth 64 <<< 0 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      if_true, if_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]

end ShrincsGolfCandidate.V3.SignBgsSignature
