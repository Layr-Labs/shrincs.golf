import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.WotsDpData

/-!
# Generalized Carry Codebooks (`S = 2,889 B`)

Leaves `Codebook.lean` untouched (so `D180/*`, `Fable/*`, `RhoB2/*`, `RhoB3/*`, `RhoGlue/*`,
`OccProbBridge2899`, `BlindBoundPrm2899`, `BlindBound2899Core` compile unchanged) and adds:

1. **Bijective two-half constant-sum WOTS+C unranking** (`unrankWotsCarry`, `rankWotsCarry`):
   Exact bijection `wotsCarryEquiv (l : Nat) : Fin (N_HTX l) ≃ { v : WotsDigits // wotsValidX l v }`,
   matching the RV64IM `decode_wots` / `dw_unrank_half` algorithm bit-for-bit.
2. **`H_wots` carry decoder** (`decodeHWotsCarry`, `decodeHWotsFor`):
   Reads `u = ans[0..136)` (`BitVec 136`), divides by `489 * htCarryP l` to obtain `(rank, rem)`,
   `payload = rem / 489`, accepts structurally iff `rank < N_HTX l`.
   - Every `(v, target)` with `wotsValidX l v` and `target < htCarryP l` has exact preimage count `489 * 2^120`.
   - `wotsTwistEquiv`: for `l < 4` and `target < htCarryP l`, there is `e : BitVec 256 ≃ BitVec 256`
     such that `∀ a, decodeHWotsFor l target (e a) = decodeHWots l a`.
   - `decodeHWotsCarry_allOnes`: `BitVec.allOnes 256` is rejected on every layer.
3. **`H_msg` dummy-gate carry decoder** (`decodeHMsgCarry`, `decodeHMsgFor`):
   `payload = gate40 ans / T_GATE`, accepts structurally iff `payload < Q_MSG` (`71,203`),
   `W2, W3 < BGS_LIM4`, and `pos < POS_LIMIT`.
   - `hMsgTwist`: explicit constructive bijection `BitVec 256 ≃ BitVec 256` satisfying
     `∀ a, decodeHMsgFor target (hMsgTwist target ht a) = decodeHMsg a`.
   - `decodeHMsgCarry_allOnes`: `BitVec.allOnes 256` is rejected.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryCodebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.WotsDpData
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-! ### 1. Two-half constant-sum unranking (`Fin (N_HTX l) ≃ {v // wotsValidX l v}`) -/

/-- Exact DP count for `k` digits in `Fin w`, sum `s`, and `c ∈ {0, 1}` copies of `sp = w - 2`. -/
def halfDp (w sp k c s : Nat) : Nat := dpCnt w sp k c s

/-- Split count at left-half sum `sL` for `(h, w, sp, V)`. -/
def halfSplitCount (h w sp V sL : Nat) : Nat :=
  let sR := V - sL
  halfDp w sp h 0 sL * halfDp w sp h 0 sR +
  halfDp w sp h 0 sL * halfDp w sp h 1 sR +
  halfDp w sp h 1 sL * halfDp w sp h 0 sR

/-- Prefix sum `∑_{j < sL} halfSplitCount h w sp V j`. -/
def halfSplitPref (h w sp V sL : Nat) : Nat :=
  ∑ j ∈ Finset.range sL, halfSplitCount h w sp V j

theorem halfSplitPref_zero (h w sp V : Nat) : halfSplitPref h w sp V 0 = 0 := by
  simp [halfSplitPref]

theorem halfSplitPref_succ (h w sp V sL : Nat) :
    halfSplitPref h w sp V (sL + 1) = halfSplitPref h w sp V sL + halfSplitCount h w sp V sL := by
  simp [halfSplitPref, Finset.sum_range_succ]

theorem halfSplitPref_mono (h w sp V : Nat) {a b : Nat} (hab : a ≤ b) :
    halfSplitPref h w sp V a ≤ halfSplitPref h w sp V b := by
  unfold halfSplitPref
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Lexicographic unranking of a single half of length `k`, sum `s`, exact count `c ∈ {0, 1}` of `sp`. -/
def unrankHalfDigit (w sp rl rkk rs rk : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, rkk, rk)
  | fuel + 1 =>
    let d := w - (fuel + 1)
    if d = sp then
      if rkk = 0 then unrankHalfDigit w sp rl rkk rs rk fuel
      else
        let cnt := if d ≤ rs then halfDp w sp rl 0 (rs - d) else 0
        if rk < cnt then (d, 0, rk)
        else unrankHalfDigit w sp rl rkk rs (rk - cnt) fuel
    else
      let cnt := if d ≤ rs then halfDp w sp rl rkk (rs - d) else 0
      if rk < cnt then (d, rkk, rk)
      else unrankHalfDigit w sp rl rkk rs (rk - cnt) fuel

def unrankHalf (w sp : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, rkk, rs, rk =>
    let (d, nk, rk') := unrankHalfDigit w sp k rkk rs rk w
    d :: unrankHalf w sp k nk (rs - d) rk'

/-- Exact inverse ranking of a single half (`List Nat` of length `k`). -/
def rankHalfDigitSum (w sp rl rkk rs d : Nat) : Nat :=
  ∑ d' ∈ Finset.range d,
    if d' = sp then
      if rkk = 0 then 0 else if d' ≤ rs then halfDp w sp rl 0 (rs - d') else 0
    else
      if d' ≤ rs then halfDp w sp rl rkk (rs - d') else 0

def rankHalf (w sp : Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _ => 0
  | _, _, _, [] => 0
  | k + 1, rkk, rs, d :: rest =>
    let nk := if d = sp then rkk - 1 else rkk
    rankHalfDigitSum w sp k rkk rs d + rankHalf w sp k nk (rs - d) rest

private theorem dpCnt_eq_sum_head (w sp k rkk rs : Nat) (hrkk : rkk ≤ 1) :
    halfDp w sp (k + 1) rkk rs = rankHalfDigitSum w sp k rkk rs w := by
  unfold halfDp rankHalfDigitSum
  simp only [halfDp]
  conv_lhs => unfold dpCnt
  apply Finset.sum_congr rfl
  intro d _
  by_cases hds : d ≤ rs <;> by_cases hdb : d = sp <;> by_cases hc0 : rkk = 0 <;>
    simp [hds, hdb, hc0, show rkk - 1 = 0 by omega]

private theorem unrankHalfDigit_spec (w sp rl rkk rs : Nat) (hrkk : rkk ≤ 1) :
    ∀ (fuel rk : Nat), fuel ≤ w →
      rk < rankHalfDigitSum w sp rl rkk rs w - rankHalfDigitSum w sp rl rkk rs (w - fuel) →
      let res := unrankHalfDigit w sp rl rkk rs rk fuel
      let d := res.1; let nk := res.2.1; let rk' := res.2.2
      w - fuel ≤ d ∧ d < w ∧ d ≤ rs ∧
      (d = sp → rkk = 1 ∧ nk = 0) ∧ (d ≠ sp → nk = rkk) ∧
      nk ≤ 1 ∧ rk' < halfDp w sp rl nk (rs - d) ∧
      rankHalfDigitSum w sp rl rkk rs (w - fuel) + rk =
        rankHalfDigitSum w sp rl rkk rs d + rk' := by
  intro fuel
  induction fuel with
  | zero =>
    intro rk _ hlt
    simp only [Nat.sub_zero, Nat.sub_self] at hlt
    omega
  | succ fuel ih =>
    intro rk hfw hlt
    have hwf : w - fuel = (w - (fuel + 1)) + 1 := by omega
    set d0 := w - (fuel + 1)
    let term : Nat → Nat := fun d' =>
      if d' = sp then
        if rkk = 0 then 0 else if d' ≤ rs then halfDp w sp rl 0 (rs - d') else 0
      else
        if d' ≤ rs then halfDp w sp rl rkk (rs - d') else 0
    have hstep : rankHalfDigitSum w sp rl rkk rs (w - fuel) =
        rankHalfDigitSum w sp rl rkk rs d0 + term d0 := by
      rw [hwf]; unfold rankHalfDigitSum; rw [Finset.sum_range_succ]
    have hmono : rankHalfDigitSum w sp rl rkk rs (w - fuel) ≤ rankHalfDigitSum w sp rl rkk rs w := by
      unfold rankHalfDigitSum
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hstep_val : unrankHalfDigit w sp rl rkk rs rk (fuel + 1) =
        if d0 = sp then
          if rkk = 0 then unrankHalfDigit w sp rl rkk rs rk fuel
          else let cnt := if d0 ≤ rs then halfDp w sp rl 0 (rs - d0) else 0
               if rk < cnt then (d0, 0, rk) else unrankHalfDigit w sp rl rkk rs (rk - cnt) fuel
        else let cnt := if d0 ≤ rs then halfDp w sp rl rkk (rs - d0) else 0
             if rk < cnt then (d0, rkk, rk) else unrankHalfDigit w sp rl rkk rs (rk - cnt) fuel := rfl
    dsimp only
    rw [hstep_val]
    by_cases hsp : d0 = sp
    · rw [if_pos hsp]
      by_cases hc0 : rkk = 0
      · rw [if_pos hc0]
        have ht0 : term d0 = 0 := by simp [term, hsp, hc0]
        rw [ht0, Nat.add_zero] at hstep
        have hih := ih rk (by omega) (by omega)
        refine ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
          hih.2.2.2.2.2.2.1, by rw [← hstep]; exact hih.2.2.2.2.2.2.2⟩
      · rw [if_neg hc0]
        dsimp only
        set cnt := if d0 ≤ rs then halfDp w sp rl 0 (rs - d0) else 0
        have ht : term d0 = cnt := by simp [term, hsp, hc0, cnt]
        by_cases hrk : rk < cnt
        · rw [if_pos hrk]
          dsimp only
          have hdle : d0 ≤ rs := by
            by_contra hnot; simp [cnt, hnot] at hrk
          have hcnt : cnt = halfDp w sp rl 0 (rs - d0) := by simp [cnt, hdle]
          refine ⟨le_rfl, by omega, hdle, fun _ => ⟨by omega, rfl⟩, fun hne => absurd hsp hne,
            by omega, by omega, rfl⟩
        · rw [if_neg hrk]
          have hih := ih (rk - cnt) (by omega) (by rw [hstep, ht]; omega)
          refine ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.1, ?_⟩
          have hsum := hih.2.2.2.2.2.2.2
          rw [hstep, ht] at hsum; omega
    · rw [if_neg hsp]
      dsimp only
      set cnt := if d0 ≤ rs then halfDp w sp rl rkk (rs - d0) else 0
      have ht : term d0 = cnt := by simp [term, hsp, cnt]
      by_cases hrk : rk < cnt
      · rw [if_pos hrk]
        dsimp only
        have hdle : d0 ≤ rs := by
          by_contra hnot; simp [cnt, hnot] at hrk
        have hcnt : cnt = halfDp w sp rl rkk (rs - d0) := by simp [cnt, hdle]
        refine ⟨le_rfl, by omega, hdle, fun heq => absurd heq hsp, fun _ => rfl,
          hrkk, by omega, rfl⟩
      · rw [if_neg hrk]
        have hih := ih (rk - cnt) (by omega) (by rw [hstep, ht]; omega)
        refine ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
          hih.2.2.2.2.2.2.1, ?_⟩
        have hsum := hih.2.2.2.2.2.2.2
        rw [hstep, ht] at hsum; omega

/-- Full validity + inverse ranking for `unrankHalf`. -/
theorem unrankHalf_spec (w sp : Nat) : ∀ (k rkk rs rk : Nat),
    rkk ≤ 1 → rk < halfDp w sp k rkk rs →
    let ds := unrankHalf w sp k rkk rs rk
    ds.length = k ∧
    (∀ d ∈ ds, d < w) ∧
    ds.sum = rs ∧
    (ds.filter (· == sp)).length = rkk ∧
    rankHalf w sp k rkk rs ds = rk := by
  intro k
  induction k with
  | zero =>
    intro rkk rs rk _ hlt
    unfold halfDp dpCnt at hlt
    have h0 : rs = 0 ∧ rkk = 0 := by
      by_contra hne
      simp only [not_and_or] at hne
      rcases hne with h1 | h2
      · simp [h1] at hlt
      · simp [h2] at hlt
    simp [unrankHalf, rankHalf, h0.1, h0.2]
    rw [h0.1, h0.2] at hlt; simp at hlt; omega
  | succ k ih =>
    intro rkk rs rk hrkk hlt
    have h0 : rankHalfDigitSum w sp k rkk rs 0 = 0 := by simp [rankHalfDigitSum]
    have htot := dpCnt_eq_sum_head w sp k rkk rs hrkk
    have hdig := unrankHalfDigit_spec w sp k rkk rs hrkk w rk le_rfl (by
      rw [Nat.sub_self, h0, Nat.sub_zero, ← htot]; exact hlt)
    simp only [Nat.sub_self, h0, Nat.zero_add] at hdig
    set res := unrankHalfDigit w sp k rkk rs rk w
    have hrec : unrankHalf w sp (k + 1) rkk rs rk = res.1 :: unrankHalf w sp k res.2.1 (rs - res.1) res.2.2 := rfl
    have hih := ih res.2.1 (rs - res.1) res.2.2 hdig.2.2.2.2.2.1 hdig.2.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrec, List.length_cons, hih.1]
    · intro d hd
      rw [hrec, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact hdig.2.1
      · exact hih.2.1 d hd'
    · rw [hrec, List.sum_cons]
      have hs := hih.2.2.1
      have hdle := hdig.2.2.1
      omega
    · rw [hrec, List.filter_cons]
      have hcf := hih.2.2.2.1
      by_cases hsp : res.1 = sp
      · have ⟨hr1, hnk0⟩ := hdig.2.2.2.1 hsp
        have hbeq : (res.1 == sp) = true := beq_iff_eq.mpr hsp
        simp only [hbeq, ↓reduceIte, List.length_cons]
        rw [hcf, hnk0, hr1]
      · have hnk := hdig.2.2.2.2.1 hsp
        have hbeq : (res.1 == sp) = false := beq_false_of_ne hsp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hcf, hnk]
    · rw [hrec]
      simp only [rankHalf]
      have hnk : (if res.1 = sp then rkk - 1 else rkk) = res.2.1 := by
        by_cases hsp : res.1 = sp
        · have ⟨hr1, hnk0⟩ := hdig.2.2.2.1 hsp; simp [hsp, hr1, hnk0]
        · simp [hsp, hdig.2.2.2.2.1 hsp]
      rw [hnk, hih.2.2.2.2, ← hdig.2.2.2.2.2.2.2]

/-- Total count across all splits equals `dpCnt w sp (2*h) 0 V + dpCnt w sp (2*h) 1 V`. -/
theorem sum_halfSplitCount_eq_card (h w sp V : Nat) :
    halfSplitPref h w sp V (V + 1) = dpCnt w sp (h + h) 0 V + dpCnt w sp (h + h) 1 V := by
  -- Prove via bijection on `(Fin (h + h) → Fin w)` split into left `Fin h` and right `Fin h`.
  have hL : ∀ k c s, halfDp w sp k c s =
      (Finset.univ.filter (fun u : Fin k → Fin w => ∑ i, (u i).val = s ∧ cntEq sp u = c)).card :=
    fun k c s => (card_fin_sum_cnt_eq w sp k c s).symm
  rw [← card_fin_sum_cnt_eq w sp (h + h) 0 V, ← card_fin_sum_cnt_eq w sp (h + h) 1 V]
  have hunion : (Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u ≤ 1)).card =
      (Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u = 0)).card +
      (Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u = 1)).card := by
    have hs : Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u ≤ 1) =
        Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u = 0) ∪
        Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u = 1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hs, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  rw [← hunion]
  -- Fiber by left-half sum `sL ∈ Finset.range (V + 1)`
  let sumL : (Fin (h + h) → Fin w) → Nat := fun u => ∑ i : Fin h, (u ⟨i.val, by omega⟩).val
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (h + h) → Fin w => ∑ i, (u i).val = V ∧ cntEq sp u ≤ 1),
      sumL u ∈ Finset.range (V + 1) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_range]
    have hsplit : ∑ i : Fin (h + h), (u i).val =
        sumL u + ∑ i : Fin h, (u ⟨h + i.val, by omega⟩).val := by
      rw [Fin.sum_univ_add]; rfl
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  unfold halfSplitPref
  apply Finset.sum_congr rfl
  intro sL hsL
  have hsLle : sL ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsL)
  simp only [halfSplitCount, hL]
  let S (c s : Nat) := Finset.univ.filter (fun u : Fin h → Fin w => ∑ i, (u i).val = s ∧ cntEq sp u = c)
  change (S 0 sL).card * (S 0 (V - sL)).card + (S 0 sL).card * (S 1 (V - sL)).card +
      (S 1 sL).card * (S 0 (V - sL)).card = _
  rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_product]
  let P00 := S 0 sL ×ˢ S 0 (V - sL)
  let P01 := S 0 sL ×ˢ S 1 (V - sL)
  let P10 := S 1 sL ×ˢ S 0 (V - sL)
  have hd01 : Disjoint P00 P01 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [P00, P01, S, Finset.mem_product, Finset.mem_filter] at hp1 hp2; omega
  have hd012 : Disjoint (P00 ∪ P01) P10 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [P00, P01, P10, S, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    rcases hp1 with hp1 | hp1 <;> omega
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
  apply Finset.card_bij (fun (p : (Fin h → Fin w) × (Fin h → Fin w)) _ =>
    fun i : Fin (h + h) => if hi : i.val < h then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - h, by omega⟩)
  · intro p hp
    simp only [P00, P01, P10, S, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    have hsum_add : (∑ i : Fin (h + h),
        (if hi : i.val < h then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - h, by omega⟩).val) =
        (∑ i : Fin h, (p.1 i).val) + (∑ i : Fin h, (p.2 i).val) := by
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      · apply Finset.sum_congr rfl; intro i _; simp [show ¬ (h + i.val < h) by omega]
    have hcnt_add : cntEq sp (fun i : Fin (h + h) =>
        if hi : i.val < h then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - h, by omega⟩) =
        cntEq sp p.1 + cntEq sp p.2 := by
      unfold cntEq; rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      · apply Finset.sum_congr rfl; intro i _; simp [show ¬ (h + i.val < h) by omega]
    have hsumL_eq : sumL (fun i : Fin (h + h) =>
        if hi : i.val < h then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - h, by omega⟩) =
        ∑ i : Fin h, (p.1 i).val := by
      unfold sumL; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    rw [hsum_add, hcnt_add, hsumL_eq]
    rcases hp with (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by omega, by omega⟩, h1⟩
  · intro p1 _ p2 _ heq
    apply Prod.ext
    · funext i
      have := congrFun heq ⟨i.val, by omega⟩
      simpa [i.isLt] using this
    · funext i
      have := congrFun heq ⟨h + i.val, by omega⟩
      simpa [show ¬ (h + i.val < h) by omega] using this
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨⟨hsum, hcnt⟩, hsumL⟩ := hu
    let p1 : Fin h → Fin w := fun i => u ⟨i.val, by omega⟩
    let p2 : Fin h → Fin w := fun i => u ⟨h + i.val, by omega⟩
    have hsum_add : (∑ i : Fin (h + h), (u i).val) = (∑ i : Fin h, (p1 i).val) + (∑ i : Fin h, (p2 i).val) := by
      rw [Fin.sum_univ_add]; rfl
    have hcnt_add : cntEq sp u = cntEq sp p1 + cntEq sp p2 := by
      unfold cntEq; rw [Fin.sum_univ_add]; rfl
    refine ⟨(p1, p2), ?_, ?_⟩
    · simp only [P00, P01, P10, S, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hs1 : ∑ i : Fin h, (p1 i).val = sL := hsumL
      have hs2 : ∑ i : Fin h, (p2 i).val = V - sL := by omega
      have hc : cntEq sp p1 + cntEq sp p2 ≤ 1 := by omega
      by_cases hc1 : cntEq sp p1 = 0
      · by_cases hc2 : cntEq sp p2 = 0
        · exact Or.inl (Or.inl ⟨⟨hs1, hc1⟩, ⟨hs2, hc2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨hs1, hc1⟩, ⟨hs2, by omega⟩⟩)
      · exact Or.inr ⟨⟨hs1, by omega⟩, ⟨hs2, by omega⟩⟩
    · funext i
      by_cases hi : i.val < h
      · simp [p1, hi]
      · simp only [hi, ↓reduceDIte, p2]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Binary search for the largest `lo ≤ hi` with `halfSplitPref h w sp V lo ≤ rank`. -/
def findSplitGo (h w sp V rank : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if halfSplitPref h w sp V mid ≤ rank then findSplitGo h w sp V rank fuel mid hi
      else findSplitGo h w sp V rank fuel lo (mid - 1)
    else lo

def findSplit (h w sp V rank : Nat) : Nat := findSplitGo h w sp V rank 12 0 V

private theorem findSplitGo_spec (h w sp V rank : Nat) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel →
      halfSplitPref h w sp V lo ≤ rank →
      rank < halfSplitPref h w sp V (hi + 1) →
      let sL := findSplitGo h w sp V rank fuel lo hi
      lo ≤ sL ∧ sL ≤ hi ∧
      halfSplitPref h w sp V sL ≤ rank ∧ rank < halfSplitPref h w sp V (sL + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hspan hlo hhi
    have heq : lo = hi := by omega
    subst heq
    exact ⟨le_rfl, le_rfl, hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hle hspan hlo hhi
    simp only [findSplitGo]
    split_ifs with hlt hmid
    · set mid := (lo + hi + 1) / 2
      have hih := ih mid hi (by omega) (by rw [pow_succ] at hspan; omega) hmid hhi
      exact ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2⟩
    · set mid := (lo + hi + 1) / 2
      have hih := ih lo (mid - 1) (by omega) (by rw [pow_succ] at hspan; omega) hlo
        (by rw [show mid - 1 + 1 = mid by omega]; omega)
      exact ⟨hih.1, by omega, hih.2.2.1, hih.2.2.2⟩
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hlo, hhi⟩

/-- Convert a list of `L` digits (`< w ≤ 80`) into `WotsDigits` (padded with zeros to length 24). -/
def listToWotsDigits (ds : List Nat) : WotsDigits :=
  fun i => ⟨ds.getD i.val 0 % 80, Nat.mod_lt _ (by decide)⟩

/-- Unrank `rank < N_HTX l` into `WotsDigits` (matches RV64IM `decode_wots` bit-for-bit). -/
def unrankWotsCarry (l rank : Nat) : WotsDigits :=
  let h := htL l / 2
  let w := htW l
  let sp := w - 2
  let V := htV l
  let sL := findSplit h w sp V rank
  let sR := V - sL
  let sub := rank - halfSplitPref h w sp V sL
  let d0L := halfDp w sp h 0 sL
  let d0R := halfDp w sp h 0 sR
  let d1R := halfDp w sp h 1 sR
  let c00 := d0L * d0R
  let c01 := d0L * d1R
  let (kL, kR, nR, sub') :=
    if sub < c00 then (0, 0, d0R, sub)
    else if sub < c00 + c01 then (0, 1, d1R, sub - c00)
    else (1, 0, d0R, sub - c00 - c01)
  let rL := sub' / nR
  let rR := sub' % nR
  listToWotsDigits (unrankHalf w sp h kL sL rL ++ unrankHalf w sp h kR sR rR)

/-- Exact inverse rank of a valid `WotsDigits` at layer `l`. -/
def rankWotsCarry (l : Nat) (v : WotsDigits) : Nat :=
  let h := htL l / 2
  let w := htW l
  let sp := w - 2
  let V := htV l
  let ls := List.ofFn fun i : Fin h => (v ⟨i.val, by have := htL_le_24 l; omega⟩).val
  let rs := List.ofFn fun i : Fin h => (v ⟨h + i.val, by have := htL_le_24 l; omega⟩).val
  let sL := ls.sum
  let sR := V - sL
  let kL := (ls.filter (· == sp)).length
  let kR := (rs.filter (· == sp)).length
  let d0L := halfDp w sp h 0 sL
  let d0R := halfDp w sp h 0 sR
  let d1R := halfDp w sp h 1 sR
  let rL := rankHalf w sp h kL sL ls
  let rR := rankHalf w sp h kR sR rs
  let offset :=
    if kL = 0 ∧ kR = 0 then rL * d0R + rR
    else if kL = 0 ∧ kR = 1 then d0L * d0R + (rL * d1R + rR)
    else d0L * d0R + d0L * d1R + (rL * d0R + rR)
  halfSplitPref h w sp V sL + offset

private theorem htL_even (l : Nat) : htL l / 2 + htL l / 2 = htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem htV_lt_4096 (l : Nat) : htV l < 2 ^ 12 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htV]

private theorem halfSplitPref_total (l : Nat) :
    halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) (htV l + 1) = N_HTX l := by
  rw [sum_halfSplitCount_eq_card, htL_even, ← card_validWotsX l]
  rw [← card_fin_sum_cnt_eq, ← card_fin_sum_cnt_eq]
  have hunion :
      (Finset.univ.filter (fun u : Fin (htL l) → Fin (htW l) => ∑ i, (u i).val = htV l ∧ cntEq (htW l - 2) u = 0)).card +
      (Finset.univ.filter (fun u : Fin (htL l) → Fin (htW l) => ∑ i, (u i).val = htV l ∧ cntEq (htW l - 2) u = 1)).card =
      (Finset.univ.filter (fun u : Fin (htL l) → Fin (htW l) => ∑ i, (u i).val = htV l ∧ cntEq (htW l - 2) u ≤ 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  rw [hunion]
  clear hunion
  have hL24 := htL_le_24 l
  have hw80 := htW_le_80 l
  apply Finset.card_bij (fun (u : Fin (htL l) → Fin (htW l)) _ =>
    fun i : Fin 24 => if hi : i.val < htL l then ⟨(u ⟨i.val, hi⟩).val, lt_of_lt_of_le (u _).isLt hw80⟩ else ⟨0, by decide⟩)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; dsimp only; split_ifs with hi
      · exact (u ⟨i.val, hi⟩).isLt
      · exact htW_pos l
    · intro i hi; simp [show ¬ (i.val < htL l) by omega]
    · unfold wotsSum
      rw [← hu.1]
      have h1 : (∑ i : Fin 24, (if hi : i.val < htL l then (⟨(u ⟨i.val, hi⟩).val, lt_of_lt_of_le (u _).isLt hw80⟩ : Fin 80) else ⟨0, by decide⟩).val) =
          ∑ i ∈ Finset.range 24, if hi : i < htL l then (u ⟨i, hi⟩).val else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [h1, show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
      have hz : ∑ i ∈ Finset.range (24 - htL l), (if hi : htL l + i < htL l then (u ⟨htL l + i, hi⟩).val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp [show ¬ (htL l + i < htL l) by omega]
      rw [hz, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · unfold wotsStep1Count
      have h1 : (∑ i : Fin 24, if i.val < htL l ∧
            (if hi : i.val < htL l then (⟨(u ⟨i.val, hi⟩).val, lt_of_lt_of_le (u _).isLt hw80⟩ : Fin 80) else ⟨0, by decide⟩).val = htW l - 2 then 1 else 0) =
          ∑ i ∈ Finset.range 24, if hi : i < htL l then (if (u ⟨i, hi⟩).val = htW l - 2 then 1 else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp_all
      rw [h1, show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
      have hz : ∑ i ∈ Finset.range (24 - htL l),
          (if hi : htL l + i < htL l then (if (u ⟨htL l + i, hi⟩).val = htW l - 2 then 1 else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp [show ¬ (htL l + i < htL l) by omega]
      rw [hz, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
      have hcnt : cntEq (htW l - 2) u = ∑ i : Fin (htL l), if hi : i.val < htL l then (if (u ⟨i.val, hi⟩).val = htW l - 2 then 1 else 0) else 0 := by
        unfold cntEq; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      rw [← hcnt]; exact hu.2
  · intro u1 _ u2 _ heq
    funext i
    have hval := congrArg (fun f : WotsDigits => (f ⟨i.val, by omega⟩).val) heq
    simp only [i.isLt, ↓reduceDIte] at hval
    exact Fin.ext hval
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨fun i : Fin (htL l) => ⟨(v ⟨i.val, by omega⟩).val, hv.1.1 _⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hs := hv.1.2.2; unfold wotsSum at hs
        rw [← hs]
        have h1 : (∑ i : Fin 24, (v i).val) = ∑ i ∈ Finset.range 24, (if hi : i < 24 then (v ⟨i, hi⟩).val else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
        have h24 : Finset.range 24 = Finset.range (htL l + (24 - htL l)) :=
          congrArg Finset.range (Nat.add_sub_of_le hL24).symm
        rw [h1, h24, Finset.sum_range_add]
        have hz : ∑ i ∈ Finset.range (24 - htL l), (if hi : htL l + i < 24 then (v ⟨htL l + i, hi⟩).val else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          split_ifs with hlt
          · exact hv.1.2.1 ⟨htL l + i, hlt⟩ (Nat.le_add_right _ _)
          · rfl
        rw [hz, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _; simp [show i.val < 24 by omega]
      · have hc := hv.2; unfold wotsStep1Count at hc
        unfold cntEq
        have h1 : (∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) =
            ∑ i ∈ Finset.range 24, if hi : i < htL l then (if (v ⟨i, by omega⟩).val = htW l - 2 then 1 else 0) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _
          by_cases hi : i.val < htL l <;> simp [hi]
        have h24 : Finset.range 24 = Finset.range (htL l + (24 - htL l)) :=
          congrArg Finset.range (Nat.add_sub_of_le hL24).symm
        rw [h1, h24, Finset.sum_range_add] at hc
        have hz : ∑ i ∈ Finset.range (24 - htL l),
            (if hi : htL l + i < htL l then (if (v ⟨htL l + i, by omega⟩).val = htW l - 2 then 1 else 0) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _; simp [show ¬ (htL l + i < htL l) by omega]
        rw [hz, Nat.add_zero, ← Fin.sum_univ_eq_sum_range] at hc
        refine le_trans (le_of_eq ?_) hc
        apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · funext i
      apply Fin.ext
      by_cases hi : i.val < htL l
      · simp [hi]
      · simp [hi, hv.1.2.1 i (by omega)]

private theorem listToWotsDigits_valid (l : Nat) (ds : List Nat)
    (hlen : ds.length = htL l) (hlt : ∀ d ∈ ds, d < htW l)
    (hsum : ds.sum = htV l) (hcnt : (ds.filter (· == htW l - 2)).length ≤ 1) :
    wotsValidX l (listToWotsDigits ds) := by
  have hw80 := htW_le_80 l
  have hL24 := htL_le_24 l
  have hget : ∀ i : Fin 24, (listToWotsDigits ds i).val = ds.getD i.val 0 := by
    intro i
    simp only [listToWotsDigits]
    by_cases hi : i.val < ds.length
    · have hmem : ds.getD i.val 0 ∈ ds := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (hlt _ hmem) hw80)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; rw [hget i]
    by_cases hi : i.val < ds.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hlt _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact htW_pos l
  · intro i hi; rw [hget i, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · unfold wotsSum
    have h1 : (∑ i : Fin 24, (listToWotsDigits ds i).val) = ∑ i ∈ Finset.range (htL l), ds.getD i 0 := by
      have h24 : (∑ i : Fin 24, (listToWotsDigits ds i).val) = ∑ i ∈ Finset.range 24, ds.getD i 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => ds.getD i 0) 24]
        exact Finset.sum_congr rfl fun i _ => hget i
      rw [h24, show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range (24 - htL l), ds.getD (htL l + i) 0 = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hzero, Nat.add_zero]
    rw [h1, ← hlen]
    have hsum_getD : ∀ (ys : List Nat), ∑ i ∈ Finset.range ys.length, ys.getD i 0 = ys.sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons x xs ihs =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ, ihs]
    rw [hsum_getD ds, hsum]
  · unfold wotsStep1Count
    have h24 : (∑ i : Fin 24, if i.val < htL l ∧ (listToWotsDigits ds i).val = htW l - 2 then 1 else 0) =
        ∑ i ∈ Finset.range (htL l), if ds.getD i 0 = htW l - 2 then 1 else 0 := by
      have ha : (∑ i : Fin 24, if i.val < htL l ∧ (listToWotsDigits ds i).val = htW l - 2 then 1 else 0) =
          ∑ i ∈ Finset.range 24, if i < htL l ∧ ds.getD i 0 = htW l - 2 then 1 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if i < htL l ∧ ds.getD i 0 = htW l - 2 then 1 else 0) 24]
        exact Finset.sum_congr rfl fun i _ => by rw [hget i]
      rw [ha, show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range (24 - htL l), (if htL l + i < htL l ∧ ds.getD (htL l + i) 0 = htW l - 2 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        simp [show ¬ (htL l + i < htL l) by omega]
      rw [hzero, Nat.add_zero]
      apply Finset.sum_congr rfl; intro i hi
      simp [Finset.mem_range.mp hi]
    rw [h24, ← hlen]
    have hflt : ∀ (ys : List Nat) (b : Nat),
        (∑ i ∈ Finset.range ys.length, if ys.getD i 0 = b then 1 else 0) = (ys.filter (· == b)).length := by
      intro ys b
      induction ys with
      | nil => simp
      | cons x xs ihs =>
        rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
        simp only [List.getD_cons_zero, List.getD_cons_succ, ihs]
        by_cases hxb : x = b <;> simp [hxb, Nat.add_comm]
    rw [hflt]; exact hcnt

/-- Main theorem: `unrankWotsCarry l` produces a valid codeword AND `rankWotsCarry l` inverts it. -/
theorem unrankWotsCarry_spec (l rank : Nat) (hrank : rank < N_HTX l) :
    wotsValidX l (unrankWotsCarry l rank) ∧ rankWotsCarry l (unrankWotsCarry l rank) = rank := by
  set h := htL l / 2
  set w := htW l
  set sp := w - 2
  set V := htV l
  have hfs := findSplitGo_spec h w sp V rank 12 0 V (Nat.zero_le V) (by have := htV_lt_4096 l; omega)
    (by simp [halfSplitPref_zero]) (by rw [halfSplitPref_total]; exact hrank)
  set sL := findSplit h w sp V rank
  have hsLle : sL ≤ V := hfs.2.1
  have hpref_le : halfSplitPref h w sp V sL ≤ rank := hfs.2.2.1
  have hpref_lt : rank < halfSplitPref h w sp V (sL + 1) := hfs.2.2.2
  rw [halfSplitPref_succ] at hpref_lt
  set sR := V - sL
  set sub := rank - halfSplitPref h w sp V sL
  have hsub_lt : sub < halfSplitCount h w sp V sL := by omega
  set d0L := halfDp w sp h 0 sL
  set d1L := halfDp w sp h 1 sL
  set d0R := halfDp w sp h 0 sR
  set d1R := halfDp w sp h 1 sR
  set c00 := d0L * d0R
  set c01 := d0L * d1R
  set c10 := d1L * d0R
  -- Analyze the 3 split cases (kL, kR) ∈ {(0,0), (0,1), (1,0)}
  have h3 : ∃ kL kR nR sub',
      kL ≤ 1 ∧ kR ≤ 1 ∧ kL + kR ≤ 1 ∧ 0 < nR ∧
      sub' / nR < halfDp w sp h kL sL ∧
      sub' % nR < halfDp w sp h kR sR ∧
      (let p := if sub < c00 then (0, 0, d0R, sub)
        else if sub < c00 + c01 then (0, 1, d1R, sub - c00)
        else (1, 0, d0R, sub - c00 - c01)
       p = (kL, kR, nR, sub')) ∧
      (if kL = 0 ∧ kR = 0 then (sub' / nR) * d0R + (sub' % nR)
       else if kL = 0 ∧ kR = 1 then c00 + ((sub' / nR) * d1R + (sub' % nR))
       else c00 + c01 + ((sub' / nR) * d0R + (sub' % nR))) = sub := by
    by_cases h1 : sub < c00
    · have hd0R_pos : 0 < d0R := Nat.pos_of_ne_zero (by rintro he; simp [c00, he] at h1)
      refine ⟨0, 0, d0R, sub, by omega, by omega, by omega, hd0R_pos,
        (Nat.div_lt_iff_lt_mul hd0R_pos).mpr h1, Nat.mod_lt _ hd0R_pos,
        by simp [h1], by simp [Nat.div_add_mod']⟩
    · by_cases h2 : sub < c00 + c01
      · have hd1R_pos : 0 < d1R := Nat.pos_of_ne_zero (by rintro he; simp [c01, he] at h2; omega)
        refine ⟨0, 1, d1R, sub - c00, by omega, by omega, by omega, hd1R_pos,
          (Nat.div_lt_iff_lt_mul hd1R_pos).mpr (by change sub - c00 < d0L * d1R; change sub < c00 + d0L * d1R at h2; omega),
          Nat.mod_lt _ hd1R_pos,
          by simp [h1, h2], by simp [Nat.div_add_mod']; omega⟩
      · have h3lt : sub - c00 - c01 < c10 := by
          change sub < c00 + c01 + c10 at hsub_lt; omega
        have hd0R_pos : 0 < d0R := Nat.pos_of_ne_zero (by rintro he; simp [c10, he] at h3lt)
        refine ⟨1, 0, d0R, sub - c00 - c01, by omega, by omega, by omega, hd0R_pos,
          (Nat.div_lt_iff_lt_mul hd0R_pos).mpr h3lt, Nat.mod_lt _ hd0R_pos,
          by simp [h1, h2], by simp [Nat.div_add_mod']; omega⟩
  obtain ⟨kL, kR, nR, sub', hkL, hkR, hkSum, hnR, hrL, hrR, htuple, hsub_eq⟩ := h3
  have huL := unrankHalf_spec w sp h kL sL (sub' / nR) hkL hrL
  have huR := unrankHalf_spec w sp h kR sR (sub' % nR) hkR hrR
  set ls := unrankHalf w sp h kL sL (sub' / nR)
  set rs := unrankHalf w sp h kR sR (sub' % nR)
  have hu_eq : unrankWotsCarry l rank = listToWotsDigits (ls ++ rs) := by
    unfold unrankWotsCarry
    dsimp only
    rw [show findSplit h w sp V rank = sL from rfl, htuple]
  rw [hu_eq]
  have hval : wotsValidX l (listToWotsDigits (ls ++ rs)) := by
    apply listToWotsDigits_valid l (ls ++ rs)
    · rw [List.length_append, huL.1, huR.1, htL_even]
    · intro d hd
      rcases List.mem_append.mp hd with h' | h'
      · exact huL.2.1 d h'
      · exact huR.2.1 d h'
    · rw [List.sum_append, huL.2.2.1, huR.2.2.1]; omega
    · rw [List.filter_append, List.length_append, huL.2.2.2.1, huR.2.2.2.1]; exact hkSum
  refine ⟨hval, ?_⟩
  -- Prove rankWotsCarry recovers `rank`
  have hw80 := htW_le_80 l
  have hls_eq : (List.ofFn fun i : Fin h => (listToWotsDigits (ls ++ rs) ⟨i.val, by have := htL_le_24 l; omega⟩).val) = ls := by
    apply List.ext_getElem
    · simp [huL.1]
    · intro i hi1 hi2
      have hi : i < h := by simpa using hi1
      simp only [List.getElem_ofFn, listToWotsDigits]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [huL.1]; exact hi),
        List.getElem?_eq_getElem (by rw [huL.1]; exact hi), Option.getD_some]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (huL.2.1 _ (List.getElem_mem _)) hw80)
  have hrs_eq : (List.ofFn fun i : Fin h => (listToWotsDigits (ls ++ rs) ⟨h + i.val, by have := htL_le_24 l; omega⟩).val) = rs := by
    apply List.ext_getElem
    · simp [huR.1]
    · intro i hi1 hi2
      have hi : i < h := by simpa using hi1
      simp only [List.getElem_ofFn, listToWotsDigits]
      have hlenL : ls.length = h := huL.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show h + i - ls.length = i by omega,
        List.getElem?_eq_getElem (by rw [huR.1]; exact hi), Option.getD_some]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (huR.2.1 _ (List.getElem_mem _)) hw80)
  unfold rankWotsCarry
  dsimp only
  change halfSplitPref h w sp V _ + _ = rank
  rw [hls_eq, hrs_eq, huL.2.2.1, huL.2.2.2.1, huR.2.2.2.1, huL.2.2.2.2, huR.2.2.2.2, hsub_eq]
  omega

/-- Exact bijection `Fin (N_HTX l) ≃ { v : WotsDigits // wotsValidX l v }`. -/
noncomputable def wotsCarryEquiv (l : Nat) : Fin (N_HTX l) ≃ { v : WotsDigits // wotsValidX l v } := by
  let f : Fin (N_HTX l) → { v : WotsDigits // wotsValidX l v } :=
    fun r => ⟨unrankWotsCarry l r.val, (unrankWotsCarry_spec l r.val r.isLt).1⟩
  have hinj : Function.Injective f := by
    intro r1 r2 heq
    have hv : unrankWotsCarry l r1.val = unrankWotsCarry l r2.val := congrArg Subtype.val heq
    apply Fin.ext
    rw [← (unrankWotsCarry_spec l r1.val r1.isLt).2, hv, (unrankWotsCarry_spec l r2.val r2.isLt).2]
  have hcard : Fintype.card (Fin (N_HTX l)) = Fintype.card { v : WotsDigits // wotsValidX l v } := by
    rw [Fintype.card_fin, Fintype.card_subtype, card_validWotsX]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

theorem wotsCarryEquiv_apply (l : Nat) (r : Fin (N_HTX l)) :
    (wotsCarryEquiv l r).val = unrankWotsCarry l r.val := rfl

/-! ### 2. `H_wots` carry decoder & exact `489 / 2^136` twist bijection -/

/-- Structural `H_wots` carry decoder: reads `u = ans[0..136)`, divides by `489 * htCarryP l`,
    accepts iff `rank < N_HTX l`, returns `(unrankWotsCarry l rank, (u % (489 * P_l)) / 489)`. -/
def decodeHWotsCarry (l : Nat) (a : BitVec 256) : Option (WotsDigits × Nat) :=
  let u := (a.extractLsb' 0 136).toNat
  let D := WOTS_HIT_K * htCarryP l
  let rank := u / D
  let payload := (u % D) / WOTS_HIT_K
  if rank < N_HTX l then some (unrankWotsCarry l rank, payload) else none

/-- Target-filtered `H_wots` carry decoder: accepts iff `decodeHWotsCarry l a = some (v, target)`. -/
def decodeHWotsFor (l target : Nat) (a : BitVec 256) : Option WotsDigits :=
  match decodeHWotsCarry l a with
  | some (v, pay) => if pay = target then some v else none
  | none => none

theorem wots_carry_fit (l : Nat) : WOTS_HIT_K * htCarryP l * N_HTX l ≤ 2 ^ 136 := by
  rcases l with _ | _ | _ | _ | n <;>
    simp [WOTS_HIT_K, htCarryP, N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]

theorem decodeHWotsCarry_payload_lt {l : Nat} {a : BitVec 256} {v : WotsDigits} {pay : Nat}
    (h : decodeHWotsCarry l a = some (v, pay)) : pay < htCarryP l := by
  unfold decodeHWotsCarry at h
  dsimp only at h
  split_ifs at h with hr
  injection h with hp
  have hpay : pay = ((a.extractLsb' 0 136).toNat % (WOTS_HIT_K * htCarryP l)) / WOTS_HIT_K :=
    (Prod.mk.inj hp).2.symm
  rw [hpay]
  have hmod := Nat.mod_lt (a.extractLsb' 0 136).toNat (Nat.mul_pos (by decide : 0 < WOTS_HIT_K) (htCarryP_pos l))
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < WOTS_HIT_K)).mpr (by rw [Nat.mul_comm (htCarryP l) WOTS_HIT_K]; exact hmod)

theorem decodeHWotsCarry_valid {l : Nat} {a : BitVec 256} {v : WotsDigits} {pay : Nat}
    (h : decodeHWotsCarry l a = some (v, pay)) : wotsValidX l v := by
  unfold decodeHWotsCarry at h
  dsimp only at h
  split_ifs at h with hr
  injection h with hp
  rw [← (Prod.mk.inj hp).1]
  exact (unrankWotsCarry_spec l _ hr).1

theorem decodeHWotsCarry_allOnes (l : Nat) : decodeHWotsCarry l (BitVec.allOnes 256) = none := by
  unfold decodeHWotsCarry
  dsimp only
  have hu : ((BitVec.allOnes 256).extractLsb' 0 136).toNat = 2 ^ 136 - 1 := by decide
  have hge : N_HTX l ≤ (2 ^ 136 - 1) / (WOTS_HIT_K * htCarryP l) := by
    rcases l with _ | _ | _ | _ | n <;>
      simp [WOTS_HIT_K, htCarryP, N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]
  rw [hu, if_neg (by omega)]

/-- Exact preimage count of any valid `v` under `decodeHWotsFor l target`: `489 * 2^120`. -/
theorem card_decodeHWotsFor_fiber (l target : Nat) (ht : target < htCarryP l)
    {v : WotsDigits} (hv : wotsValidX l v) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWotsFor l target a = some v)).card =
      WOTS_HIT_K * 2 ^ 120 := by
  set rFin : Fin (N_HTX l) := (wotsCarryEquiv l).symm ⟨v, hv⟩
  have hr_eq : unrankWotsCarry l rFin.val = v := by
    have := (wotsCarryEquiv l).apply_symm_apply ⟨v, hv⟩
    exact congrArg Subtype.val this
  have hDpos : 0 < WOTS_HIT_K * htCarryP l := Nat.mul_pos (by decide) (htCarryP_pos l)
  have hKpos : 0 < WOTS_HIT_K := by decide
  have hfit := wots_carry_fit l
  have hrem_aux : ∀ (j : Fin WOTS_HIT_K), target * WOTS_HIT_K + j.val < WOTS_HIT_K * htCarryP l := by
    intro j
    have h1 : (target + 1) * WOTS_HIT_K ≤ htCarryP l * WOTS_HIT_K := Nat.mul_le_mul_right _ ht
    have h2 : target * WOTS_HIT_K + WOTS_HIT_K = (target + 1) * WOTS_HIT_K := by ring
    have h3 : htCarryP l * WOTS_HIT_K = WOTS_HIT_K * htCarryP l := Nat.mul_comm _ _
    have hj := j.isLt; omega
  let e : { a : BitVec 256 // decodeHWotsFor l target a = some v } ≃ Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨((a.extractLsb' 0 136).toNat % (WOTS_HIT_K * htCarryP l)) % WOTS_HIT_K, Nat.mod_lt _ hKpos⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨j, hi⟩ =>
      let u := rFin.val * (WOTS_HIT_K * htCarryP l) + target * WOTS_HIT_K + j.val
      have hrem : target * WOTS_HIT_K + j.val < WOTS_HIT_K * htCarryP l := hrem_aux j
      have hu_lt : u < 2 ^ 136 := by
        have hmul : (rFin.val + 1) * (WOTS_HIT_K * htCarryP l) ≤ N_HTX l * (WOTS_HIT_K * htCarryP l) :=
          Nat.mul_le_mul_right _ rFin.isLt
        rw [Nat.mul_comm (WOTS_HIT_K * htCarryP l)] at hfit
        calc u < rFin.val * (WOTS_HIT_K * htCarryP l) + WOTS_HIT_K * htCarryP l := by omega
          _ = (rFin.val + 1) * (WOTS_HIT_K * htCarryP l) := by ring
          _ ≤ 2 ^ 136 := le_trans hmul hfit
      ⟨BitVec.cast (by decide) (hi ++ BitVec.ofNat 136 u), by
        have hex : (BitVec.cast (by decide) (hi ++ BitVec.ofNat 136 u) : BitVec 256).extractLsb' 0 136 =
            BitVec.ofNat 136 u := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
          simp [hi']
        unfold decodeHWotsFor decodeHWotsCarry
        rw [hex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_lt]
        have hu_eq : u = (target * WOTS_HIT_K + j.val) + rFin.val * (WOTS_HIT_K * htCarryP l) := by
          dsimp only [u]; omega
        have hdiv : u / (WOTS_HIT_K * htCarryP l) = rFin.val := by
          rw [hu_eq, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
        have hmod : u % (WOTS_HIT_K * htCarryP l) = target * WOTS_HIT_K + j.val := by
          rw [hu_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        have hpay : (target * WOTS_HIT_K + j.val) / WOTS_HIT_K = target := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        simp [hdiv, hmod, hpay, rFin.isLt, hr_eq]⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext
      dsimp only
      unfold decodeHWotsFor decodeHWotsCarry at ha
      dsimp only at ha
      split_ifs at ha with hr
      · dsimp only at ha
        split_ifs at ha with hp
        injection ha with hv_eq
        have hr_val : (a.extractLsb' 0 136).toNat / (WOTS_HIT_K * htCarryP l) = rFin.val := by
          have h1 := (unrankWotsCarry_spec l _ hr).2
          have h2 := (unrankWotsCarry_spec l rFin.val rFin.isLt).2
          rw [hv_eq, ← hr_eq] at h1; exact h1.symm.trans h2
        have hu_rec : rFin.val * (WOTS_HIT_K * htCarryP l) + target * WOTS_HIT_K +
            ((a.extractLsb' 0 136).toNat % (WOTS_HIT_K * htCarryP l)) % WOTS_HIT_K =
            (a.extractLsb' 0 136).toNat := by
          rw [← hr_val, ← hp]
          set u := (a.extractLsb' 0 136).toNat
          set D := WOTS_HIT_K * htCarryP l
          have h1 := Nat.div_add_mod u D
          have h2 := Nat.div_add_mod (u % D) WOTS_HIT_K
          rw [Nat.mul_comm D] at h1
          rw [Nat.mul_comm WOTS_HIT_K] at h2
          omega
        rw [hu_rec]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.getLsbD_extractLsb']
        by_cases h136 : i < 136
        · simp [h136]
        · simp [h136, show i - 136 < 120 by omega, show 136 + (i - 136) = i by omega]
    right_inv := fun ⟨j, hi⟩ => by
      dsimp only
      set u := rFin.val * (WOTS_HIT_K * htCarryP l) + target * WOTS_HIT_K + j.val
      have hrem : target * WOTS_HIT_K + j.val < WOTS_HIT_K * htCarryP l := hrem_aux j
      have hu_lt : u < 2 ^ 136 := by
        have hmul : (rFin.val + 1) * (WOTS_HIT_K * htCarryP l) ≤ N_HTX l * (WOTS_HIT_K * htCarryP l) :=
          Nat.mul_le_mul_right _ rFin.isLt
        rw [Nat.mul_comm (WOTS_HIT_K * htCarryP l)] at hfit
        calc u < rFin.val * (WOTS_HIT_K * htCarryP l) + WOTS_HIT_K * htCarryP l := by omega
          _ = (rFin.val + 1) * (WOTS_HIT_K * htCarryP l) := by ring
          _ ≤ 2 ^ 136 := le_trans hmul hfit
      have hex0 : (BitVec.cast (by decide) (hi ++ BitVec.ofNat 136 u) : BitVec 256).extractLsb' 0 136 =
          BitVec.ofNat 136 u := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp [hi']
      have hex1 : (BitVec.cast (by decide) (hi ++ BitVec.ofNat 136 u) : BitVec 256).extractLsb' 136 120 = hi := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp [hi', show ¬ (136 + i < 136) by omega]
      refine Prod.ext (Fin.ext ?_) hex1
      dsimp only
      rw [hex0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_lt]
      have hu_eq : u = (target * WOTS_HIT_K + j.val) + rFin.val * (WOTS_HIT_K * htCarryP l) := by
        dsimp only [u]; omega
      have hmod : u % (WOTS_HIT_K * htCarryP l) = target * WOTS_HIT_K + j.val := by
        rw [hu_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
      rw [hmod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_bitVec_any]

/-- Exact preimage count of any valid `v` under 595f695's `decodeHWots l`: also `489 * 2^120`. -/
theorem card_decodeHWots_fiber (l : Nat) {v : WotsDigits} (hv : wotsValidX l v) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = some v)).card =
      WOTS_HIT_K * 2 ^ 120 := by
  have hW1 := htW1_pos l
  have h0 := wotsEnc0_lt hv.1
  have h1 := wotsEnc1_lt hv.1
  have hc1 := wots_cap1 l
  let e : { a : BitVec 256 // decodeHWots l a = some v } ≃ Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨(hWotsW1 a).toNat / htW1 l, (Nat.div_lt_iff_lt_mul hW1).mpr ((decodeHWots_some_iff l a v).mp ha).2.2.1⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨j, hi⟩ =>
      ⟨hwBuild hi (wotsEnc0 l v) (wotsEnc1 l v + htW1 l * j.val), decodeHWots_hwBuild l hi hv j.isLt⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      obtain ⟨_, he0, _, he1⟩ := (decodeHWots_some_iff l a v).mp ha
      rw [← he0, ← he1, Nat.mod_add_div]
      exact hwBuild_eta a
    right_inv := fun ⟨j, hi⟩ => by
      dsimp only
      have hlt1 : wotsEnc1 l v + htW1 l * j.val < 2 ^ 72 := by
        have : htW1 l * j.val + htW1 l ≤ htW1 l * WOTS_HIT_K := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ j.isLt
        rw [Nat.mul_comm WOTS_HIT_K] at hc1; omega
      refine Prod.ext (Fin.ext ?_) (hi_hwBuild hi _ _)
      dsimp only
      rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt hlt1, Nat.add_mul_div_left _ _ hW1,
        Nat.div_eq_of_lt h1, Nat.zero_add]
  }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_bitVec_any]

/-- **Fiber-preserving bijection `BitVec 256 ≃ BitVec 256`** matching `decodeHWotsFor l target` to `decodeHWots l`! -/
theorem exists_wotsTwistEquiv (l target : Nat) (ht : target < htCarryP l) :
    ∃ e : BitVec 256 ≃ BitVec 256, ∀ a : BitVec 256, decodeHWotsFor l target (e a) = decodeHWots l a := by
  classical
  have hfiber_card : ∀ o : Option WotsDigits,
      Fintype.card { a : BitVec 256 // decodeHWots l a = o } =
      Fintype.card { a : BitVec 256 // decodeHWotsFor l target a = o } := by
    intro o
    cases o with
    | some v =>
      rw [Fintype.card_subtype, Fintype.card_subtype]
      by_cases hv : wotsValidX l v
      · rw [card_decodeHWots_fiber l hv, card_decodeHWotsFor_fiber l target ht hv]
      · have h1 : Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = some v) = ∅ := by
          apply Finset.filter_false_of_mem; intro a _ h
          exact hv ((decodeHWots_some_iff l a v).mp h).1
        have h2 : Finset.univ.filter (fun a : BitVec 256 => decodeHWotsFor l target a = some v) = ∅ := by
          apply Finset.filter_false_of_mem; intro a _ h
          unfold decodeHWotsFor at h
          cases hc : decodeHWotsCarry l a with
          | none => simp [hc] at h
          | some p =>
            simp only [hc] at h; split_ifs at h with hp
            · injection h with hv'; rw [← hv'] at hv; exact hv (decodeHWotsCarry_valid hc)
        rw [h1, h2]
    | none =>
      -- Both `isSome` sets have total card `489 * N_HTX l * 2^120`, so complements have equal card!
      have htot1 : (Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = none)).card +
          (Finset.univ.filter (fun a : BitVec 256 => (decodeHWots l a).isSome = true)).card = 2 ^ 256 := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = none) ∪
              Finset.univ.filter (fun a : BitVec 256 => (decodeHWots l a).isSome = true) = Finset.univ := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases decodeHWots l a <;> simp
          rw [hu, Finset.card_univ, card_bitVec_any]
        · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; simp at h2
      have htot2 : (Finset.univ.filter (fun a : BitVec 256 => decodeHWotsFor l target a = none)).card +
          (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true)).card = 2 ^ 256 := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : Finset.univ.filter (fun a : BitVec 256 => decodeHWotsFor l target a = none) ∪
              Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true) = Finset.univ := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases decodeHWotsFor l target a <;> simp
          rw [hu, Finset.card_univ, card_bitVec_any]
        · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; simp at h2
      have hsome2 : (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true)).card =
          WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
        have hmaps : ∀ a ∈ Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true),
            decodeHWotsFor l target a ∈ (Finset.univ.filter (wotsValidX l)).image some := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ha
          rw [hv]; apply Finset.mem_image.mpr
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          unfold decodeHWotsFor at hv
          cases hc : decodeHWotsCarry l a with
          | none => simp [hc] at hv
          | some p =>
            simp only [hc] at hv; split_ifs at hv with hp
            injection hv with hv'; rw [← hv']; exact decodeHWotsCarry_valid hc
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        have hconst : ∀ v ∈ Finset.univ.filter (wotsValidX l),
            (Finset.filter (fun a => decodeHWotsFor l target a = some v)
              (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true))).card =
            WOTS_HIT_K * 2 ^ 120 := by
          intro v hv
          rw [Finset.filter_filter]
          have hfeq : Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsFor l target a).isSome = true ∧
              decodeHWotsFor l target a = some v) =
              Finset.univ.filter (fun a : BitVec 256 => decodeHWotsFor l target a = some v) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro h; rw [h]; rfl
          rw [hfeq, card_decodeHWotsFor_fiber l target ht (Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_validWotsX]; ring
      rw [card_decodeHWots_some] at htot1
      rw [hsome2] at htot2
      rw [Fintype.card_subtype, Fintype.card_subtype]
      omega
  let fibEquiv : ∀ o : Option WotsDigits,
      { a : BitVec 256 // decodeHWots l a = o } ≃ { a : BitVec 256 // decodeHWotsFor l target a = o } :=
    fun o => Fintype.equivOfCardEq (hfiber_card o)
  let e1 : BitVec 256 ≃ Σ o : Option WotsDigits, { a : BitVec 256 // decodeHWots l a = o } :=
    (Equiv.sigmaFiberEquiv (decodeHWots l)).symm
  let e2 : (Σ o : Option WotsDigits, { a : BitVec 256 // decodeHWotsFor l target a = o }) ≃ BitVec 256 :=
    Equiv.sigmaFiberEquiv (decodeHWotsFor l target)
  let e : BitVec 256 ≃ BitVec 256 := e1.trans ((Equiv.sigmaCongrRight fibEquiv).trans e2)
  refine ⟨e, fun a => ?_⟩
  change decodeHWotsFor l target (fibEquiv (decodeHWots l a) ⟨a, rfl⟩).val = decodeHWots l a
  exact (fibEquiv (decodeHWots l a) ⟨a, rfl⟩).2

noncomputable def wotsTwist (l target : Nat) (ht : target < htCarryP l) : BitVec 256 ≃ BitVec 256 :=
  Classical.choose (exists_wotsTwistEquiv l target ht)

theorem decodeHWotsFor_wotsTwist (l target : Nat) (ht : target < htCarryP l) (a : BitVec 256) :
    decodeHWotsFor l target (wotsTwist l target ht a) = decodeHWots l a :=
  Classical.choose_spec (exists_wotsTwistEquiv l target ht) a

/-! ### 3. `H_msg` dummy-gate carry decoder & explicit constructive twist bijection -/

/-- Structural `H_msg` carry decoder: `payload = gate40 / T_GATE < Q_MSG`, `W2, W3 < BGS_LIM4`,
    `pos < POS_LIMIT`. -/
def decodeHMsgCarry (ans : BitVec 256) : Option (GoodDigest × Nat) :=
  let g := gate40 ans
  let pay := g / T_GATE
  if h : pay < Q_MSG ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 ∧
      (extractPos ans).toNat < POS_LIMIT then
    some ({
      pos := extractPos ans
      uIdx := extractUIdx ans
      leaves := extractLeaf ans
      ranks := extractRank ans
      inRange := h.2.2.2
    }, pay)
  else none

/-- Target-filtered `H_msg` carry decoder: accepts iff `decodeHMsgCarry ans = some (gd, target leaf3)`. -/
def decodeHMsgFor (target : Nat → Nat) (ans : BitVec 256) : Option GoodDigest :=
  match decodeHMsgCarry ans with
  | some (gd, pay) => if pay = target (gd.pos.toNat / 2 ^ 28) then some gd else none
  | none => none

theorem decodeHMsgCarry_allOnes : decodeHMsgCarry (BitVec.allOnes 256) = none := by
  unfold decodeHMsgCarry
  dsimp only
  have hg : gate40 (BitVec.allOnes 256) / T_GATE = (2 ^ 40 - 1) / T_GATE := by decide
  have hge : Q_MSG ≤ (2 ^ 40 - 1) / T_GATE := by decide
  refine dif_neg ?_
  intro hx
  have h1 := hx.1
  rw [hg] at h1
  omega

/-- Replace the 40-bit `gate40` field of `a : BitVec 256` with `g' < 2^40`, leaving all other bits fixed. -/
irreducible_def setGate40 (a : BitVec 256) (g' : Nat) : BitVec 256 :=
  bitVecOfFn 256 fun i =>
    if i < 27 then g'.testBit i
    else if 115 ≤ i ∧ i < 128 then g'.testBit (27 + (i - 115))
    else a.getLsbD i

private theorem getLsbD_setGate40 (a : BitVec 256) (g' i : Nat) (hi : i < 256) :
    (setGate40 a g').getLsbD i =
      if i < 27 then g'.testBit i
      else if 115 ≤ i ∧ i < 128 then g'.testBit (27 + (i - 115))
      else a.getLsbD i := by
  rw [setGate40_def, getLsbD_bitVecOfFn 256 _ i hi]

private theorem gate40_setGate40 (a : BitVec 256) {g' : Nat} (hg' : g' < 2 ^ 40) :
    gate40 (setGate40 a g') = g' := by
  unfold gate40 extractGateHi
  have hlo : ((setGate40 a g').extractLsb' 0 27).toNat = g' % 2 ^ 27 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
    by_cases hj : j < 27
    · rw [Nat.zero_add, getLsbD_setGate40 a g' j (by omega)]; simp [hj]
    · simp [hj]
  have hhi : ((setGate40 a g').extractLsb' 115 13).toNat = g' / 2 ^ 27 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    by_cases hj : j < 13
    · rw [Nat.testBit_div_two_pow, getLsbD_setGate40 a g' (115 + j) (by omega)]
      simp only [hj, decide_true, Bool.true_and, show ¬ (115 + j < 27) by omega,
        show 115 ≤ 115 + j by omega, show 115 + j < 128 by omega, and_self, ↓reduceIte]
      rw [show 27 + (115 + j - 115) = j + 27 by omega]
    · simp only [hj, decide_false, Bool.false_and]
      have hdiv : g' / 2 ^ 27 < 2 ^ 13 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      have hle : 2 ^ 13 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hdiv hle)).symm
  rw [hlo, hhi, Nat.mul_comm (2 ^ 27), Nat.mod_add_div']

private theorem extractPos_setGate40 (a : BitVec 256) (g' : Nat) :
    extractPos (setGate40 a g') = extractPos a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractPos, extractPos, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_setGate40 a g' (27 + i) (by omega)]
  simp [show ¬ (27 + i < 27) by omega, show ¬ (115 ≤ 27 + i) by omega]

private theorem extractUIdx_setGate40 (a : BitVec 256) (g' : Nat) :
    extractUIdx (setGate40 a g') = extractUIdx a := by
  apply Fin.ext; dsimp only [extractUIdx]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_setGate40 a g' (112 + i) (by omega)]
  simp [show ¬ (112 + i < 27) by omega, show ¬ (115 ≤ 112 + i) by omega]

private theorem extractLeaf_setGate40 (a : BitVec 256) (g' : Nat) (s : Fin BGS_R) :
    extractLeaf (setGate40 a g') s = extractLeaf a s := by
  apply Fin.ext; dsimp only [extractLeaf]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hs := s.isLt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_setGate40 a g' (64 + 6 * s.val + i) (by unfold BGS_R at hs; omega)]
  simp [show ¬ (64 + 6 * s.val + i < 27) by omega, show ¬ (115 ≤ 64 + 6 * s.val + i) by unfold BGS_R at hs; omega]

private theorem hMsgW2_setGate40 (a : BitVec 256) (g' : Nat) :
    hMsgW2 (setGate40 a g') = hMsgW2 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hMsgW2, hMsgW2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_setGate40 a g' (128 + i) (by omega)]
  simp [show ¬ (128 + i < 27) by omega, show ¬ (128 + i < 128) by omega]

private theorem hMsgW3_setGate40 (a : BitVec 256) (g' : Nat) :
    hMsgW3 (setGate40 a g') = hMsgW3 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hMsgW3, hMsgW3, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_setGate40 a g' (192 + i) (by omega)]
  simp [show ¬ (192 + i < 27) by omega, show ¬ (192 + i < 128) by omega]

private theorem extractRank_setGate40 (a : BitVec 256) (g' : Nat) (s : Fin BGS_R) :
    extractRank (setGate40 a g') s = extractRank a s := by
  apply Fin.ext
  unfold extractRank
  split_ifs <;> simp only [hMsgW2_setGate40, hMsgW3_setGate40]

private theorem setGate40_setGate40 (a : BitVec 256) (g1 g2 : Nat) :
    setGate40 (setGate40 a g1) g2 = setGate40 a g2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_setGate40 _ g2 i hi, getLsbD_setGate40 a g2 i hi]
  by_cases h1 : i < 27
  · simp [h1]
  · by_cases h2 : 115 ≤ i ∧ i < 128
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, getLsbD_setGate40 a g1 i hi]

private theorem setGate40_gate40 (a : BitVec 256) : setGate40 a (gate40 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_setGate40 a (gate40 a) i hi]
  split_ifs with h1 h2
  · unfold gate40
    have hlo : ((a.extractLsb' 0 27).toNat + 2 ^ 27 * (extractGateHi a).toNat) % 2 ^ 27 =
        (a.extractLsb' 0 27).toNat := by
      rw [Nat.mul_comm (2 ^ 27), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (a.extractLsb' 0 27).isLt]
    have htb := Nat.testBit_mod_two_pow ((a.extractLsb' 0 27).toNat + 2 ^ 27 * (extractGateHi a).toNat) 27 i
    rw [hlo] at htb
    simp only [h1, decide_true, Bool.true_and] at htb
    rw [← htb, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']; simp [h1]
  · unfold gate40
    have hdiv : ((a.extractLsb' 0 27).toNat + 2 ^ 27 * (extractGateHi a).toNat) / 2 ^ 27 =
        (extractGateHi a).toNat := by
      rw [Nat.mul_comm (2 ^ 27), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (a.extractLsb' 0 27).isLt, Nat.zero_add]
    rw [Nat.add_comm 27 (i - 115), ← Nat.testBit_div_two_pow, hdiv, BitVec.testBit_toNat,
      extractGateHi, BitVec.getLsbD_extractLsb']
    simp [show i - 115 < 13 by omega, show 115 + (i - 115) = i by omega]
  · rfl

/-- Explicit constructive `H_msg` twist bijection `BitVec 256 ≃ BitVec 256` shifting `gate40 / T_GATE`
    by `target leaf3` mod `Q_MSG` when `leaf3 < 416` and `gate40 < Q_MSG * T_GATE`. -/
def hMsgTwistFun (target : Nat → Nat) (a : BitVec 256) : BitVec 256 :=
  let g := gate40 a
  let lf := (extractPos a).toNat / 2 ^ 28
  if lf < 416 ∧ g < Q_MSG * T_GATE then
    setGate40 a (((g / T_GATE + target lf) % Q_MSG) * T_GATE + g % T_GATE)
  else a

def hMsgTwistInvFun (target : Nat → Nat) (a : BitVec 256) : BitVec 256 :=
  let g := gate40 a
  let lf := (extractPos a).toNat / 2 ^ 28
  if lf < 416 ∧ g < Q_MSG * T_GATE then
    setGate40 a (((g / T_GATE + (Q_MSG - target lf)) % Q_MSG) * T_GATE + g % T_GATE)
  else a

private theorem hMsgTwist_bound (p rem : Nat) (hp : p < Q_MSG) (hrem : rem < T_GATE) :
    p * T_GATE + rem < Q_MSG * T_GATE := by
  have : (p + 1) * T_GATE ≤ Q_MSG * T_GATE := Nat.mul_le_mul_right _ hp
  calc p * T_GATE + rem < p * T_GATE + T_GATE := by omega
    _ = (p + 1) * T_GATE := by ring
    _ ≤ Q_MSG * T_GATE := this

def hMsgTwist (target : Nat → Nat) (ht : ∀ lf < 416, target lf < Q_MSG) : BitVec 256 ≃ BitVec 256 where
  toFun := hMsgTwistFun target
  invFun := hMsgTwistInvFun target
  left_inv a := by
    unfold hMsgTwistInvFun hMsgTwistFun
    dsimp only
    by_cases h : (extractPos a).toNat / 2 ^ 28 < 416 ∧ gate40 a < Q_MSG * T_GATE
    · rw [if_pos h]
      set g := gate40 a; set lf := (extractPos a).toNat / 2 ^ 28
      set p := (g / T_GATE + target lf) % Q_MSG
      have hp : p < Q_MSG := Nat.mod_lt _ qMsg_pos
      have hrem : g % T_GATE < T_GATE := Nat.mod_lt _ (by decide)
      have hg' : p * T_GATE + g % T_GATE < Q_MSG * T_GATE := hMsgTwist_bound p (g % T_GATE) hp hrem
      have hg40 : p * T_GATE + g % T_GATE < 2 ^ 40 := lt_of_lt_of_le hg' qMsg_mul_tGate_le
      rw [extractPos_setGate40, gate40_setGate40 a hg40, if_pos ⟨h.1, hg'⟩, setGate40_setGate40]
      have hTpos : 0 < T_GATE := by decide
      have hdiv_p : (p * T_GATE + g % T_GATE) / T_GATE = p := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hTpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
      have hmod_p : (p * T_GATE + g % T_GATE) % T_GATE = g % T_GATE := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
      rw [hdiv_p, hmod_p]
      have hpg : g / T_GATE < Q_MSG := (Nat.div_lt_iff_lt_mul hTpos).mpr h.2
      have htlf := ht lf h.1
      have hmod : (p + (Q_MSG - target lf)) % Q_MSG = g / T_GATE := by
        dsimp only [p]
        rw [Nat.mod_add_mod, show g / T_GATE + target lf + (Q_MSG - target lf) = g / T_GATE + Q_MSG by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hpg]
      rw [hmod, Nat.div_add_mod']
      exact setGate40_gate40 a
    · rw [if_neg h, if_neg h]
  right_inv a := by
    unfold hMsgTwistFun hMsgTwistInvFun
    dsimp only
    by_cases h : (extractPos a).toNat / 2 ^ 28 < 416 ∧ gate40 a < Q_MSG * T_GATE
    · rw [if_pos h]
      set g := gate40 a; set lf := (extractPos a).toNat / 2 ^ 28
      set p := (g / T_GATE + (Q_MSG - target lf)) % Q_MSG
      have hp : p < Q_MSG := Nat.mod_lt _ qMsg_pos
      have hrem : g % T_GATE < T_GATE := Nat.mod_lt _ (by decide)
      have hg' : p * T_GATE + g % T_GATE < Q_MSG * T_GATE := hMsgTwist_bound p (g % T_GATE) hp hrem
      have hg40 : p * T_GATE + g % T_GATE < 2 ^ 40 := lt_of_lt_of_le hg' qMsg_mul_tGate_le
      rw [extractPos_setGate40, gate40_setGate40 a hg40, if_pos ⟨h.1, hg'⟩, setGate40_setGate40]
      have hTpos : 0 < T_GATE := by decide
      have hdiv_p : (p * T_GATE + g % T_GATE) / T_GATE = p := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hTpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
      have hmod_p : (p * T_GATE + g % T_GATE) % T_GATE = g % T_GATE := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
      rw [hdiv_p, hmod_p]
      have hpg : g / T_GATE < Q_MSG := (Nat.div_lt_iff_lt_mul hTpos).mpr h.2
      have htlf := ht lf h.1
      have hmod : (p + target lf) % Q_MSG = g / T_GATE := by
        dsimp only [p]
        rw [Nat.mod_add_mod, show g / T_GATE + (Q_MSG - target lf) + target lf = g / T_GATE + Q_MSG by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hpg]
      rw [hmod, Nat.div_add_mod']
      exact setGate40_gate40 a
    · rw [if_neg h, if_neg h]

/-- **Exact `H_msg` correspondence**: `decodeHMsgFor target (hMsgTwist target ht a) = decodeHMsg a`! -/
theorem decodeHMsgFor_hMsgTwist (target : Nat → Nat) (ht : ∀ lf < 416, target lf < Q_MSG) (a : BitVec 256) :
    decodeHMsgFor target (hMsgTwist target ht a) = decodeHMsg a := by
  change decodeHMsgFor target (hMsgTwistFun target a) = decodeHMsg a
  have hTpos : 0 < T_GATE := by decide
  by_cases h : (extractPos a).toNat / 2 ^ 28 < 416 ∧ gate40 a < Q_MSG * T_GATE
  · have htw : hMsgTwistFun target a =
        setGate40 a (((gate40 a / T_GATE + target ((extractPos a).toNat / 2 ^ 28)) % Q_MSG) * T_GATE + gate40 a % T_GATE) := by
      unfold hMsgTwistFun; dsimp only; exact if_pos h
    rw [htw]
    set g := gate40 a
    set lf := (extractPos a).toNat / 2 ^ 28
    set p := (g / T_GATE + target lf) % Q_MSG
    set g' := p * T_GATE + g % T_GATE
    have hp : p < Q_MSG := Nat.mod_lt _ qMsg_pos
    have hrem : g % T_GATE < T_GATE := Nat.mod_lt _ hTpos
    have hg' : g' < Q_MSG * T_GATE := hMsgTwist_bound p (g % T_GATE) hp hrem
    have hg40 : g' < 2 ^ 40 := lt_of_lt_of_le hg' qMsg_mul_tGate_le
    have hdiv_p : g' / T_GATE = p := by
      dsimp only [g']
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hTpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
    have htlf := ht lf h.1
    have hpg : g / T_GATE < Q_MSG := (Nat.div_lt_iff_lt_mul hTpos).mpr h.2
    have hp_iff : p = target lf ↔ g < T_GATE := by
      constructor
      · intro heq
        have h0 : g / T_GATE = 0 := by
          by_contra hne
          dsimp only [p] at heq
          by_cases hsum : g / T_GATE + target lf < Q_MSG
          · rw [Nat.mod_eq_of_lt hsum] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        have := Nat.div_add_mod g T_GATE
        rw [h0, Nat.mul_zero, Nat.zero_add] at this
        omega
      · intro hlt
        dsimp only [p]
        rw [Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt htlf]
    have hgate : gate40 (setGate40 a g') / T_GATE = p := by
      rw [gate40_setGate40 a hg40, hdiv_p]
    have hw2 : hMsgW2 (setGate40 a g') = hMsgW2 a := hMsgW2_setGate40 a g'
    have hw3 : hMsgW3 (setGate40 a g') = hMsgW3 a := hMsgW3_setGate40 a g'
    have hpos : extractPos (setGate40 a g') = extractPos a := extractPos_setGate40 a g'
    have hcond_eq : (gate40 (setGate40 a g') / T_GATE < Q_MSG ∧
        (hMsgW2 (setGate40 a g')).toNat < BGS_LIM4 ∧
        (hMsgW3 (setGate40 a g')).toNat < BGS_LIM4 ∧
        (extractPos (setGate40 a g')).toNat < POS_LIMIT) ↔
        ((hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 ∧
        (extractPos a).toNat < POS_LIMIT) := by
      rw [hgate, hw2, hw3, hpos]; exact ⟨fun hx => hx.2, fun hx => ⟨hp, hx⟩⟩
    unfold decodeHMsgFor decodeHMsgCarry decodeHMsg
    dsimp only
    by_cases hrest : (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 ∧
        (extractPos a).toNat < POS_LIMIT
    · rw [dif_pos (hcond_eq.mpr hrest)]
      dsimp only
      have hcond_if : (gate40 (setGate40 a g') / T_GATE =
          target ((extractPos (setGate40 a g')).toNat / 2 ^ 28)) ↔ g < T_GATE := by
        rw [hgate, hpos]; exact hp_iff
      by_cases hgT : g < T_GATE
      · rw [if_pos (hcond_if.mpr hgT), dif_pos ⟨hgT, hrest⟩]
        congr 1
        apply GoodDigest.ext' hpos (extractUIdx_setGate40 a g')
        · funext s; exact extractLeaf_setGate40 a g' s
        · funext s; exact extractRank_setGate40 a g' s
      · rw [if_neg (mt hcond_if.mp hgT), dif_neg (by intro hx; exact hgT hx.1)]
    · rw [dif_neg (mt hcond_eq.mp hrest), dif_neg (fun hx => hrest hx.2)]
  · have htw : hMsgTwistFun target a = a := by
      unfold hMsgTwistFun; dsimp only; exact if_neg h
    rw [htw]
    have hnot : ¬ (gate40 a < T_GATE ∧ (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 ∧
        (extractPos a).toNat < POS_LIMIT) := by
      rintro ⟨hg, _, _, hpos⟩
      apply h
      refine ⟨?_, lt_of_lt_of_le hg (by have := qMsg_pos; nlinarith)⟩
      unfold POS_LIMIT HT_INST at hpos; omega
    have hnot2 : ¬ (gate40 a / T_GATE < Q_MSG ∧ (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 ∧
        (extractPos a).toNat < POS_LIMIT) := by
      rintro ⟨hg, _, _, hpos⟩
      apply h
      refine ⟨?_, (Nat.div_lt_iff_lt_mul hTpos).mp hg⟩
      unfold POS_LIMIT HT_INST at hpos; omega
    unfold decodeHMsgFor decodeHMsgCarry decodeHMsg
    dsimp only
    rw [dif_neg hnot2, dif_neg hnot]

end ShrincsGolfCandidate.Bgs4.CarryCodebook
