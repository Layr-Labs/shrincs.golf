import ShrincsGolfCandidate.V3.VerifyHypertree

namespace ShrincsGolfCandidate.V3.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyHt

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def htSpec (h : Hash) (sig : Sig) (treeIdx : Nat) : (fuel j : Nat) → Node → Option Node × Nat
  | 0, _, cur => (some cur, 0)
  | fuel + 1, j, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      match v3VerifyHtLayerRecF h treeIdx l (sig.ht l) cur with
      | none => (none, 1)
      | some mid =>
        let tail := htSpec h sig treeIdx fuel (j + 1) mid
        (tail.1, recoveredOffset h treeIdx l (sig.ht l) cur + successfulCalls l treeIdx + tail.2)
    else (some cur, 0)

theorem htOn_correct (h : Hash) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) :
    let actual := htOn h sig treeIdx.val fuel j i cur
    let required := htSpec h sig treeIdx.val fuel j cur
    actual.node = required.1 ∧ required.2 ≤ actual.calls := by
  induction fuel generalizing j i cur with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    dsimp only
    rw [htOn, htSpec]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      let step := layerRecOn h i treeIdx.val l (sig.ht l) cur
      have correct : step.node = _ := layer_rec_correct h i treeIdx.val l (sig.ht l) cur
      have bounds := layer_rec_bounds h i treeIdx l (sig.ht l) cur
      change HtResult.node (match step.node with | none => _ | some _ => _) = _ ∧
        _ ≤ HtResult.calls (match step.node with | none => _ | some _ => _)
      rw [← correct]
      cases out : step.node with
      | none => exact ⟨rfl, bounds.1⟩
      | some mid =>
        have thisStep : step.calls = recoveredOffset h treeIdx.val l (sig.ht l) cur + successfulCalls l treeIdx.val :=
          bounds.2.2 (by rw [out]; rfl)
        obtain ⟨node, rest⟩ := ih (j + 1) (i + step.calls) mid
        exact ⟨node, thisStep ▸ Nat.add_le_add_left rest
          (recoveredOffset h treeIdx.val l (sig.ht l) cur + successfulCalls l treeIdx.val)⟩
    · rw [dif_neg hj, dif_neg hj]
      exact ⟨rfl, Nat.le_refl _⟩

private theorem xmssLevelCount_pow2 (h d : Nat) (hd : d ≤ h) :
    xmssLevelCount (2 ^ h) d = 2 ^ (h - d) := by
  induction d with
  | zero => simp [xmssLevelCount]
  | succ d ih =>
    rw [xmssLevelCount_succ_right, ih (by omega)]
    have hsplit : h - d = (h - (d + 1)) + 1 := by omega
    rw [hsplit, Nat.pow_succ]
    omega

private theorem xor1_lt_pow2 {x k : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) : (x ^^^ 1) < 2 ^ k :=
  Nat.xor_lt_two_pow hx (Nat.one_lt_two_pow (by omega))

private theorem xmssMergeCount_full (l : Fin 4) (hpow : htN l = 2 ^ htH l) (treeIdx : Nat) :
    xmssMergeCount l (htLeafIdx treeIdx l) = htH l := by
  unfold xmssMergeCount
  have hleaf : htLeafIdx treeIdx l < 2 ^ htH l := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hterm (d : Fin (htH l)) :
      (if ((htLeafIdx treeIdx l / 2 ^ d.val) ^^^ 1) < xmssLevelCount (htN l) d.val then 1 else 0) = 1 := by
    rw [hpow, xmssLevelCount_pow2 (htH l) d.val d.isLt.le]
    have hdiv : htLeafIdx treeIdx l / 2 ^ d.val < 2 ^ (htH l - d.val) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d.val), ← Nat.pow_add,
        show htH l - d.val + d.val = htH l by omega]
      exact hleaf
    rw [if_pos (xor1_lt_pow2 (by omega) hdiv)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem totalHt_spec (h : Hash) (sig : Sig) (treeIdx : Nat) (root : Node) (pk : PublicKey) :
    let ht := htSpec h sig treeIdx 4 0 root
    let layer := fun (l : Fin 4) r => v3VerifyHtLayerRecF h treeIdx l (sig.ht l) r
    (acceptRoot ht.1 pk = match layer 0 root with
      | none => false
      | some r0 => match layer 1 r0 with
        | none => false
        | some r1 => match layer 2 r1 with
          | none => false
          | some r2 => acceptRoot (layer 3 r2) pk) ∧
    (ht.2 = match layer 0 root with
      | none => 1
      | some r0 => (recoveredOffset h treeIdx 0 (sig.ht 0) root + 464) + match layer 1 r0 with
        | none => 1
        | some r1 => (recoveredOffset h treeIdx 1 (sig.ht 1) r0 + 429) + match layer 2 r1 with
          | none => 1
          | some r2 => (recoveredOffset h treeIdx 2 (sig.ht 2) r1 + 545) + match layer 3 r2 with
            | none => 1
            | some _ => recoveredOffset h treeIdx 3 (sig.ht 3) r2 +
                (419 + xmssMergeCount 3 (htLeafIdx treeIdx 3))) := by
  intro ht layer
  have l0 : successfulCalls 0 treeIdx = 464 := by
    unfold successfulCalls; rw [xmssMergeCount_full 0 (by decide)]; decide
  have l1 : successfulCalls 1 treeIdx = 429 := by
    unfold successfulCalls; rw [xmssMergeCount_full 1 (by decide)]; decide
  have l2 : successfulCalls 2 treeIdx = 545 := by
    unfold successfulCalls; rw [xmssMergeCount_full 2 (by decide)]; decide
  have l3 : successfulCalls 3 treeIdx = 419 + xmssMergeCount 3 (htLeafIdx treeIdx 3) := rfl
  have step (l : Fin 4) (n : Nat) (r : Node) :
      htSpec h sig treeIdx (n + 1) l.val r = match layer l r with
      | none => (none, 1)
      | some mid =>
        let tail := htSpec h sig treeIdx n (l.val + 1) mid
        (tail.1, recoveredOffset h treeIdx l (sig.ht l) r + successfulCalls l treeIdx + tail.2) := by
    exact dif_pos l.isLt
  dsimp only [ht]
  rw [show htSpec h sig treeIdx 4 0 root = _ from step 0 3 root]
  cases h0 : layer 0 root with
  | none => simp only [h0, acceptRoot, and_self]
  | some r0 =>
    simp only [h0, l0, show (0 : Fin 4).val + 1 = 1 from rfl]
    rw [show htSpec h sig treeIdx 3 1 r0 = _ from step 1 2 r0]
    cases h1 : layer 1 r0 with
    | none => simp only [h1, acceptRoot, and_self]
    | some r1 =>
      simp only [h1, l1, show (1 : Fin 4).val + 1 = 2 from rfl]
      rw [show htSpec h sig treeIdx 2 2 r1 = _ from step 2 1 r1]
      cases h2 : layer 2 r1 with
      | none => simp only [h2, acceptRoot, and_self]
      | some r2 =>
        simp only [h2, l2, show (2 : Fin 4).val + 1 = 3 from rfl]
        rw [show htSpec h sig treeIdx 1 3 r2 = _ from step 3 0 r2]
        cases h3 : layer 3 r2 <;> simp only [h3, l3, htSpec, Nat.add_zero, acceptRoot, and_self]

end ShrincsGolfCandidate.V3.VerifyRun
