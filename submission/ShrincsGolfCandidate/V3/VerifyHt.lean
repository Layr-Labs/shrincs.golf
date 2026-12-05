import ShrincsGolfCandidate.V3.VerifyHtCore
import ShrincsGolfCandidate.V3.VerifyLayerRetry
import ShrincsGolfCandidate.V3.ShortVerify

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb VerifyDigits VerifyBgs

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

def layerRecOn (h : Hash) (i tree : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) : LayerResult :=
  match layerRecCtr h tree l sig cur with
  | none =>
    let n := findCtrSteps (wotsPass h tree l cur) (kHt l) sig.ctr.toNat
    ⟨none, n, n⟩
  | some c =>
    let extra := c - sig.ctr.toNat
    let out := layerOn (fun _ => h) (i + extra) tree l (withCtr sig c) cur
    ⟨out.node, extra + out.calls, extra + out.comps⟩

def recoveredOffset (h : Hash) (tree : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) : Nat :=
  ((layerRecCtr h tree l sig cur).getD sig.ctr.toNat) - sig.ctr.toNat

theorem layer_rec_correct (h : Hash) (i tree : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    (layerRecOn h i tree l sig cur).node = v3VerifyHtLayerRecF h tree l sig cur := by
  unfold layerRecOn v3VerifyHtLayerRecF
  cases layerRecCtr h tree l sig cur with
  | none => rfl
  | some c => exact layerOn_const h _ _ _ _ _

theorem layer_rec_bounds (h : Hash) (i : Nat) (tree : Fin BgsCode.HT_TOTAL_TREES) (l : Fin 4)
    (sig : HtLayerSig l) (cur : Node) :
    let r := layerRecOn h i tree.val l sig cur
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + 5 + (kHt l - 1) ∧
      (r.node.isSome = true → r.calls = recoveredOffset h tree.val l sig cur + successfulCalls l tree.val) := by
  have pos := kHt_pos l
  unfold layerRecOn
  cases found : layerRecCtr h tree.val l sig cur with
  | none =>
    have upper := RetryTrace.steps_le (wotsPass h tree.val l cur) (kHt l) sig.ctr.toNat
    have low : 1 ≤ findCtrSteps (wotsPass h tree.val l cur) (kHt l) sig.ctr.toNat := by
      cases eq : kHt l with
      | zero => omega
      | succ k => rw [findCtrSteps]; split <;> omega
    exact ⟨low, by dsimp only; omega, by intro absurd; contradiction⟩
  | some c =>
    let e := c - sig.ctr.toNat
    have hc := findCtrAux_spec' (wotsPass h tree.val l cur) _ _ c found
    have ed : e ≤ kHt l - 1 := by dsimp [e]; omega
    let r := layerOn (fun _ => h) (i + e) tree.val l (withCtr sig c) cur
    obtain ⟨one, cap, matchCalls⟩ := layerOn_bounds (fun _ => h) (i + e) tree l (withCtr sig c) cur
    change 1 ≤ e + r.calls ∧ e + r.comps ≤ _ ∧ (r.node.isSome = true → e + r.calls = _)
    have one' : 1 ≤ r.calls := one
    have cap' : r.comps ≤ acceptedCalls l + 5 := cap
    exact ⟨by omega, by omega, fun ok => by rw [recoveredOffset, found]; exact congrArg (e + ·) (matchCalls ok)⟩

theorem layer_rec_run (h : Hash) (i0 : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat} {cur : Node}
    (sig : HtLayerSig l) (head : LayerHead s l treeIdx sig.ctr.toNat cur) (ht : treeIdx < 2 ^ 37)
    (bound : sig.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l)
    (sigWots : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = sig.wots j)
    (sigTop : s.getMem (topAddr l) = sig.hi.zeroExtend 64)
    (sigAuth : ∀ j : Fin (htH l), nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = sig.auth j) :
    let out := layerRecOn h i0 treeIdx l sig cur
    ∃ k c t, k ≤ 28000 ∧ c ≤ 110000 ∧ Trace image (fun _ => h) i0 s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1edc | some root => NextLayer t l treeIdx root) ∧ HtFrame s t := by
  intro out
  obtain ⟨kb, cb, checked, kbmax, cbmax, firstPart, done⟩ := VerifyLayerRetry.search h i0 l treeIdx sig cur s head ht bound
  cases found : layerRecCtr h treeIdx l sig cur with
  | none =>
    rw [found] at done
    let n := findCtrSteps (wotsPass h treeIdx l cur) (kHt l) sig.ctr.toNat
    have shape : out = ⟨none, n, n⟩ := by change layerRecOn h i0 treeIdx l sig cur = _; rw [layerRecOn, found]
    rw [shape]
    exact ⟨_, _, checked, by omega, by omega, firstPart, done⟩
  | some c =>
    rw [found] at done
    let answer : Tape := fun _ => h
    let extra := c - sig.ctr.toNat
    let i := i0 + extra
    let chosen := withCtr sig c
    let ans := h (reqWotsDigest l.val (htLeafIdx treeIdx l) c (htTreeAddr treeIdx l) cur)
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    have passed := findCtrAux_spec' (wotsPass h treeIdx l cur) (kHt l) sig.ctr.toNat c found
    have hpass : Digits.wotsAnswer l ans = true := passed.1
    have chosenCtr : chosen.ctr.toNat = c := Nat.mod_eq_of_lt (by omega)
    have cnt : findCtrSteps (wotsPass h treeIdx l cur) (kHt l) sig.ctr.toNat = extra + 1 :=
      (RetryTrace.steps_found _ found).1
    have before := firstPart
    rw [cnt] at before
    have accepted := done
    have accept : wotsAccept l lo hi = true := accepted.passed
    have checkKeep := accepted.preserves
    have topMemChecked : checked.getMem (topAddr l) = sig.hi.zeroExtend 64 := by
      rw [checkKeep (topAddr l) (by fin_cases l <;> decide)]
      exact sigTop
    obtain ⟨kcan, start, hkcan, stCan, memCan, resCan⟩ :=
      canon_and_init checked l treeIdx lo hi sig.hi accepted.pc accepted.regs accepted.oddReg topMemChecked accept
    have seqMem : HtFrame s start := checkKeep.trans (fun a _ => memCan a)
    by_cases hcan : sig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)
    · rw [if_pos hcan] at resCan
      have digits (j : Fin (htL l)) : start.getMem (Half.addr j.val) =
          BitVec.ofNat 64 (extractDigit l lo hi j) :=
        (memCan _).trans (accepted.digits j)
      have wots (j : Fin (htL l)) : nodeAt start (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = sig.wots j :=
        (htReadNode seqMem _ (by have := j.isLt; have := sigPtrValid l; omega)).trans (sigWots j)
      let calls := chainCalls l lo hi (htL l)
      obtain ⟨kch, cch, ends, hkch, hcch, chains, endsHead, endsFrame, endNodes⟩ :=
        chains_run answer (i + 1) chosen resCan digits wots (htL l) (Nat.le_refl _)
      have afterEnds : HtFrame s ends := seqMem.trans (fun a h =>
        endsFrame a (by omega) (htInput_ne a h _ (by decide)))
      let ic := i + 1 + calls
      let values := chainEndOn answer (i + 1) l treeIdx lo hi chosen
      have data (j : Fin (htL l)) : nodeAt ends (endAddr j.val) = node129To128 (values j) :=
        (endNodes j).trans (if_pos j.isLt)
      obtain ⟨kz, cz, leafState, zkb, zcb, comp, leafHead, compMem⟩ := compress_run answer ic endsHead values data
        (wotsTopMask_chainEndOn answer (i + 1) l treeIdx lo hi chosen)
      let root := loNode (answer ic (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) values))
      have aux : HtFrame s leafState := afterEnds.trans (fun a h => compMem a (by omega))
      obtain ⟨kx, cx, rootState, kxb, cxb, pathX, xmssHead, xmssMem⟩ :=
        xmss_steps answer (ic + 1) l (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l)
          root leafState leafHead (leafIndex_lt _ _) (authArea l).1 (authArea l).2 (htH l) (Nat.le_refl _)
      let climber := xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) (authOn l chosen) root (htH l)
      have authAgree (j : Nat) (hj : j < htH l) :
          nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j)) = authOn l chosen j := by
        rw [authOn, dif_pos hj]
        exact (htReadNode aux _ (by have := (authArea l).2; omega)).trans (sigAuth ⟨j, hj⟩)
      have climbEq : xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
          (fun j => nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j))) root (htH l) = climber :=
        xmssOn_congr answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) _ _ _ _ authAgree
      rw [climbEq] at pathX xmssHead
      have result : out = ⟨climber.node, extra + (calls + 2 + climber.calls), extra + (calls + 7 + climber.calls)⟩ := by
        change layerRecOn h i0 treeIdx l sig cur = _
        simp only [layerRecOn, found]
        have eq : layerOn (fun _ => h) i treeIdx l chosen cur =
            layerAfterDigits (fun _ => h) i treeIdx l chosen (lo, hi) := by
          unfold layerOn
          rw [chosenCtr, if_pos hpass]
        change LayerResult.mk (layerOn (fun _ => h) i treeIdx l chosen cur).node
          (extra + (layerOn (fun _ => h) i treeIdx l chosen cur).calls)
          (extra + (layerOn (fun _ => h) i treeIdx l chosen cur).comps) = _
        rw [eq]
        unfold layerAfterDigits
        rw [if_pos (show chosen.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi) from hcan)]
      have stepsMax : calls ≤ 534 := (chainCalls_full _ _ _ accept).trans_le (chainMax l)
      have hc := htH_small l
      have cL := htL_le_22 l
      have remainder := Trace.ordinary stCan (chains.trans (comp.trans pathX))
      have indexEq : i + 1 = i0 + (extra + 1) := by dsimp [i]; omega
      rw [indexEq] at remainder
      have path := before.trans remainder
      have mem : HtFrame s rootState := aux.trans (fun a ha => xmssMem a (by omega))
      rw [result]
      cases eq : climber.node with
      | none =>
        refine ⟨_, _, rootState, ?_, ?_, path.costs rfl rfl ?_ ?_, ?_, mem⟩
        · omega
        · omega
        · dsimp only; omega
        · dsimp only; omega
        · simpa only [eq] using xmssHead
      | some nd =>
        rw [eq] at xmssHead
        obtain ⟨finish, fpc, src, dst, layerReg, treeReg, nd', same⟩ := xmss_finish xmssHead
        let m := xmssExit.res.toState (xmssBranch.res.toState rootState)
        let t := commitLayer.res.toState m
        have save : Steps image m 5 5 t := path_steps commitLayer trivial (init_entry m fpc)
        have doneFrame : HtFrame s t := mem.trans (fun a ha =>
          (result_frame_outside_constants commitLayer.res m 0x2240 0x2250 a (by omega) (by decide)).trans (same a))
        refine ⟨_, _, t, ?_, ?_, (path.trans (.ofSteps (finish.trans save))).costs rfl rfl ?_ ?_,
          ⟨rfl, src, dst, ?_, treeReg, nd'⟩, doneFrame⟩
        · omega
        · omega
        · dsimp only; omega
        · dsimp only; omega
        · change m.getReg .x8 + BitVec.ofNat 64 1 = _
          rw [layerReg, ofNat64_add]
    · rw [if_neg hcan] at resCan
      have result : out = ⟨none, extra + 1, extra + 1⟩ := by
        change layerRecOn h i0 treeIdx l sig cur = _
        simp only [layerRecOn, found]
        have eq : layerOn (fun _ => h) i treeIdx l chosen cur =
            layerAfterDigits (fun _ => h) i treeIdx l chosen (lo, hi) := by
          unfold layerOn
          rw [chosenCtr, if_pos hpass]
        change LayerResult.mk (layerOn (fun _ => h) i treeIdx l chosen cur).node
          (extra + (layerOn (fun _ => h) i treeIdx l chosen cur).calls)
          (extra + (layerOn (fun _ => h) i treeIdx l chosen cur).comps) = _
        rw [eq]
        unfold layerAfterDigits
        rw [if_neg (show ¬ chosen.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi) from hcan)]
      rw [result]
      exact ⟨_, _, start, by omega, by omega, before.trans (.ofSteps stCan), resCan, seqMem⟩

end ShrincsGolfCandidate.V3.VerifyHt
