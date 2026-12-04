import ShrincsGolfCandidate.V3.Compact2941.VerifyHypertree

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyHt

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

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
        have thisStep : step.calls = recoveredOffset h treeIdx.val l (sig.ht l) cur + successfulCalls l treeIdx.val := bounds.2.2 (by rw [out]; rfl)
        obtain ⟨node, rest⟩ := ih (j + 1) (i + step.calls) mid
        exact ⟨node, thisStep ▸ Nat.add_le_add_left rest (recoveredOffset h treeIdx.val l (sig.ht l) cur + successfulCalls l treeIdx.val)⟩
    · rw [dif_neg hj, dif_neg hj]
      exact ⟨rfl, Nat.le_refl _⟩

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
      | some r0 => (recoveredOffset h treeIdx 0 (sig.ht 0) root + 470) + match layer 1 r0 with
        | none => 1
        | some r1 => (recoveredOffset h treeIdx 1 (sig.ht 1) r0 + 418) + match layer 2 r1 with
          | none => 1
          | some r2 => (recoveredOffset h treeIdx 2 (sig.ht 2) r1 + 541) + match layer 3 r2 with
            | none => 1
            | some _ => recoveredOffset h treeIdx 3 (sig.ht 3) r2 + (if htLeafIdx treeIdx (3 : Fin 4) < 256 then 420 else 419)) := by
  intro ht layer
  have l0 : successfulCalls 0 treeIdx = 470 := rfl
  have l1 : successfulCalls 1 treeIdx = 418 := rfl
  have l2 : successfulCalls 2 treeIdx = 541 := rfl
  have l3 : successfulCalls 3 treeIdx = if htLeafIdx treeIdx (3 : Fin 4) < 256 then 420 else 419 := by
    change 420 - (if (3 : Nat) = 3 ∧ 256 ≤ htLeafIdx treeIdx (3 : Fin 4) then 1 else 0) = _
    by_cases h : htLeafIdx treeIdx (3 : Fin 4) < 256
    · rw [if_pos h, if_neg (by omega : ¬ ((3 : Nat) = 3 ∧ 256 ≤ htLeafIdx treeIdx (3 : Fin 4)))]
    · rw [if_neg h, if_pos ⟨rfl, by omega⟩]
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



end ShrincsGolfCandidate.V3.Compact2941.VerifyRun
