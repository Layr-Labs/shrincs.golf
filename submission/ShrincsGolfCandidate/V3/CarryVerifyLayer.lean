import ShrincsGolfCandidate.V3.CarryVerifyCompress

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec
open ShrincsGolfCandidate.V3.Digits (plainLo plainHi plainDigit plainAccept)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

def fullAuth (l : Fin 4) (sig : HtLayerSig l) (d : Node) : Fin (htH l) → Node :=
  Function.update sig.auth (authZero l) (carrySplice l (sig.auth (authZero l)) (payloadC l d.1 d.2))

def authOn (l : Fin 4) (sig : HtLayerSig l) (d : Node) (j : Nat) : Node :=
  if h : j < htH l then fullAuth l sig d ⟨j,h⟩ else (0,0)

structure LayerResult where
  node : Option (BitVec 256)
  calls : Nat
  comps : Nat

/-- HASH blocks of the layer compress: six, or seven for the 23-chain layer 3. -/
def compressBlocks (l : Fin 4) : Nat := if l.val = 3 then 7 else 6

/-- The raw top merge of the layer tree, whose full answer is the next root. -/
def topQuery (l : Fin 4) (treeIdx : Nat) (sig : HtLayerSig l) (d : Node) (cur : Node) : Query :=
  xmssQuery l (htH l) (htLeafIdx treeIdx l / 2 ^ (htH l - 1)) (htTreeAddr treeIdx l) cur
    (authOn l sig d (htH l - 1))

/-- After the Merkle levels below the top: reject, or one raw top merge. -/
def finishTop (r : XmssResult) (top : Node → BitVec 256) (base cb : Nat) : LayerResult :=
  match r.node with
  | none => ⟨none, base + 2 + r.calls, base + 1 + cb + r.calls⟩
  | some cur => ⟨some (top cur), base + 3 + r.calls, base + 2 + cb + r.calls⟩

theorem finishTop_node (r : XmssResult) (top : Node → BitVec 256) (base cb : Nat) :
    (finishTop r top base cb).node = r.node.map top := by
  unfold finishTop
  cases r.node <;> rfl

theorem finishTop_spec (r : XmssResult) (top : Node → BitVec 256) (base cb : Nat) :
    (finishTop r top base cb).node.isSome = r.node.isSome ∧
    (finishTop r top base cb).calls = base + (if r.node.isSome then 3 else 2) + r.calls ∧
    (finishTop r top base cb).comps = base + (if r.node.isSome then 2 else 1) + cb + r.calls := by
  unfold finishTop
  cases r.node <;> simp

private def layerAfterDigits (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l)
    (d : Node) : LayerResult :=
  let calls := chainCalls l (plainLo l d.1) (plainHi l d.1 d.2) (htL l)
  let ends := chainEndOn answer (i + 1) l treeIdx (plainLo l d.1) (plainHi l d.1 d.2) sig
  let q := reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
  let root := loNode (answer (i + 1 + calls) q)
  let climb := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
    (authOn l sig d) root (htH l - 1)
  finishTop climb (fun cur => answer (i + 1 + calls + 1 + climb.calls) (topQuery l treeIdx sig d cur))
    calls (compressBlocks l)

def layerOn (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : BitVec 256) :
    LayerResult :=
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (answer i q)
  if wotsValidC l d.1 d.2 then layerAfterDigits answer i treeIdx l sig d else ⟨none, 1, 1⟩

def acceptedCalls (l : Fin 4) : Nat := htL l * (htW l - 1) - htTargetSum l + htH l + 2

def successfulCalls (l : Fin 4) (treeIdx : Nat) : Nat :=
  acceptedCalls l - if l.val = 3 ∧ 384 ≤ htLeafIdx treeIdx l then 1 else 0

private theorem map_bind_eq {α β : Type} (X Y : Option α) (f : α → β) (g : α → Option β)
    (hXY : X = Y) (hfg : ∀ a, some (f a) = g a) : X.map f = Y.bind g := by
  subst hXY
  cases X with
  | none => rfl
  | some a => exact hfg a

theorem layerOn_const (h : Hash) (i treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l) (cur : BitVec 256) :
    (layerOn (fun _ => h) i treeIdx l sig cur).node = v3VerifyHtLayerF h treeIdx l sig cur := by
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (h q)
  unfold layerOn v3VerifyHtLayerF
  change (if wotsValidC l d.1 d.2 then layerAfterDigits (fun _ => h) i treeIdx l sig d else _).node =
    (if !wotsValidC l d.1 d.2 then none else _)
  cases hv : wotsValidC l d.1 d.2
  · rfl
  · have agree : chainEndOn (fun _ => h) (i+1) l treeIdx (plainLo l d.1) (plainHi l d.1 d.2) sig =
        (fun c : Fin (htL l) => wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (sig.wots c)
          (extractDigitC l d.1 d.2 c) (htW l-1-extractDigitC l d.1 d.2 c)) := by
      funext c
      rw [chainEndOn_const,plainDigit _ _ _ hv]
    rw [if_pos rfl]
    have hH := htH_pos l
    unfold layerAfterDigits authOn
    dsimp only
    rw [finishTop_node, xmssOn_const h _ l _ _ (fullAuth l sig d) _ _ (Nat.sub_le _ _)]
    unfold xmssClimbRootF
    refine map_bind_eq _ _ _ _ (by rw [agree]; rfl) (fun c => ?_)
    unfold topQuery xmssQuery authOn
    rw [dif_pos (by omega)]
    rfl

theorem layerOn_bounds (answer : Tape) (i : Nat) (treeIdx : Fin R2a.BgsCode.HT_TOTAL_TREES)
    (l : Fin 4) (sig : HtLayerSig l) (cur : BitVec 256) :
    let r := layerOn answer i treeIdx.val l sig cur
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + compressBlocks l - 1 ∧
      (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val) := by
  let d := loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx.val l) sig.ctr.toNat (htTreeAddr treeIdx.val l) cur))
  let calls := chainCalls l (plainLo l d.1) (plainHi l d.1 d.2) (htL l)
  change let r := if wotsValidC l d.1 d.2 then layerAfterDigits answer i treeIdx.val l sig d else ⟨none, 1, 1⟩
    1 ≤ r.calls ∧ r.comps ≤ acceptedCalls l + compressBlocks l - 1 ∧
      (r.node.isSome = true → r.calls = successfulCalls l treeIdx.val)
  have cb : 6 ≤ compressBlocks l ∧ compressBlocks l ≤ 7 := by unfold compressBlocks; split <;> omega
  by_cases accept : wotsValidC l d.1 d.2 = true
  · rw [if_pos accept]
    have count : calls = htL l * (htW l - 1) - htTargetSum l := chainCalls_full _ _ _ (plainAccept _ _ _ accept)
    let ends := chainEndOn answer (i + 1) l treeIdx.val (plainLo l d.1) (plainHi l d.1 d.2) sig
    let root := loNode (answer (i + 1 + calls) (reqWotsCompress (htL l) (htL_le_23 l) l.val
      (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) ends))
    let r := xmssOn answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
      (authOn l sig d) root (htH l - 1)
    let top := fun c => answer (i + 1 + calls + 1 + r.calls) (topQuery l treeIdx.val sig d c)
    have defEq : layerAfterDigits answer i treeIdx.val l sig d = finishTop r top calls (compressBlocks l) := rfl
    obtain ⟨climbLe, matched⟩ := xmssOn_counts answer (i + 1 + calls + 1) l (htLeafIdx treeIdx.val l)
      (htTreeAddr treeIdx.val l) (authOn l sig d) root (htH l - 1) (Nat.sub_le _ _) (htLeafIdx_lt_htN treeIdx l)
    change r.calls ≤ htH l - 1 at climbLe
    obtain ⟨hs, hcalls, hcomps⟩ := finishTop_spec r top calls (compressBlocks l)
    have hH := htH_pos l
    have at3 : l.val = 3 → 6 < htH l - 1 := by fin_cases l <;> decide
    dsimp only
    rw [defEq, hs, hcalls, hcomps]
    cases hn : r.node with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      refine ⟨by omega, by unfold acceptedCalls; omega, fun h => by cases h⟩
    | some c =>
      have eq := matched (by rw [hn]; rfl)
      change r.calls = htH l - 1 - (if l.val = 3 ∧ 384 ≤ htLeafIdx treeIdx.val l ∧ 6 < htH l - 1 then 1 else 0) at eq
      simp only [Option.isSome_some, if_true]
      refine ⟨by omega, by unfold acceptedCalls; omega, fun _ => ?_⟩
      unfold successfulCalls acceptedCalls
      by_cases h : l.val = 3 ∧ 384 ≤ htLeafIdx treeIdx.val l
      · rw [if_pos h]
        rw [if_pos ⟨h.1, h.2, at3 h.1⟩] at eq
        omega
      · rw [if_neg h]
        rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)] at eq
        omega
  · rw [if_neg accept]
    dsimp only
    exact ⟨by decide, by unfold acceptedCalls; omega, fun h => by contradiction⟩

structure NextLayer (s : MachineState) (l : Fin 4) (treeIdx : Nat) (root : BitVec 256) : Prop where
  pc : s.pc = 0x1808
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 (l.val + 1)
  treeReg : s.getReg .x9 = htTreeAddr treeIdx l
  rootMem : RawAt s 0x2240 root

def HtFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430) → t.getMem a = s.getMem a

theorem HtFrame.trans {s t u : MachineState} (first : HtFrame s t) (last : HtFrame t u) :
    HtFrame s u := fun a ha => (last a ha).trans (first a ha)

private theorem ChainRegs.afterDigits {s t : MachineState} {l : Fin 4} {treeIdx : Nat}
    (regs : ChainRegs s l treeIdx) (frame : CheckFrame s t) : ChainRegs t l treeIdx :=
  ⟨(frame.1 _ (by decide)).trans regs.src, (frame.1 _ (by decide)).trans regs.dst,
    (frame.1 _ (by decide)).trans regs.layerReg, (frame.1 _ (by decide)).trans regs.treeReg,
    (frame.1 _ (by decide)).trans regs.heightReg, (frame.1 _ (by decide)).trans regs.radix,
    (frame.1 _ (by decide)).trans regs.chainCount, (frame.1 _ (by decide)).trans regs.leafReg,
    (frame.2 _ (by decide)).trans regs.countMem, (frame.1 _ (by decide)).trans regs.signature⟩

private theorem authArea (l : Fin 4) : authBase l % 8 = 0 ∧ authBase l + 16 * htH l ≤ 0x2000 := by
  fin_cases l <;> decide

private theorem chainMax (l : Fin 4) : htL l * (htW l - 1) - htTargetSum l ≤ 534 := by
  fin_cases l <;> decide

private theorem htInput_ne (a : Word) (ha : a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430))
    (b : Word) (hb : 0x2430 ≤ b.toNat) : a ≠ b := by intro h; rw [h] at ha; omega

private theorem htReadNode {s t : MachineState} (frame : HtFrame s t) (n : Nat) (h : n + 8 < 0x2000) :
    nodeAt t (BitVec.ofNat 64 n) = nodeAt s (BitVec.ofNat 64 n) := by
  apply Prod.ext
  · apply frame
    left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : n < 0x2000) (by decide))]
    omega
  · apply frame
    left
    change (BitVec.ofNat 64 n + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans h (by decide))]
    exact h

theorem layer_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat} {cur : BitVec 256}
    (sig : HtLayerSig l) (head : LayerHead s l treeIdx sig.ctr.toNat cur) (ht : treeIdx < 2 ^ 37)
    (sigWots : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * j.val)) = node129To128 (sig.wots j))
    (sigTop : ∀ j : Fin (htL l), (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2)
    (sigAuth : ∀ j : Fin (htH l), nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = sig.auth j)
    (clear : carryTarget l (sig.auth (authZero l)) = 0) :
    let out := layerOn answer i treeIdx l sig cur
    ∃ k c t, k ≤ 27000 ∧ c ≤ 105000 ∧ VTrace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1c8c | some root => NextLayer t l treeIdx root) ∧ HtFrame s t := by
  intro out
  let q := reqWotsDigest l.val (htLeafIdx treeIdx l) sig.ctr.toNat (htTreeAddr treeIdx l) cur
  let d := loNode (answer i q)
  have ctrBound : sig.ctr.toNat < 2 ^ 24 := by
    have size : htCtrBits l ≤ 24 := by fin_cases l <;> decide
    exact sig.ctr.isLt.trans_le (Nat.pow_le_pow_right (by decide) size)
  obtain ⟨k0, c0, b, k0b, c0b, pre, checkHead, regs, mem0⟩ := digest_run answer i head ht ctrBound
  obtain ⟨kd, cd, checked, kdb, cdb, checkPath, checkPc, checkFrame, decodedPayload, computed⟩ := digits_check checkHead regs.dst
  have checkKeep : HtFrame s checked := fun a ha =>
    (checkFrame.2 a (by omega)).trans (mem0 a (by omega) (htInput_ne a ha _ (by decide)))
  have before := pre.trans (Trace.ofSteps checkPath)
  by_cases accept : wotsValidC l d.1 d.2 = true
  · let start := initChains.res.toState checked
    have head' : ChainRegs checked l treeIdx := regs.afterDigits checkFrame
    obtain ⟨init, first, zero, initFrame⟩ := init_chains checked l treeIdx (checkPc.trans (if_pos accept)) head'
    have seqMem : HtFrame s start := checkKeep.trans (fun a h =>
      initFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    have digits (j : Fin (htL l)) : start.getMem (Half.addr j.val) =
        BitVec.ofNat 64 (extractDigit l (plainLo l d.1) (plainHi l d.1 d.2) j) := by
      have ad := Half.addr_toNat j.val (by have := j.isLt; have := htL_le_23 l; omega)
      have hn (a : Word) (ha : 0x23d8 ≤ a.toNat) : Half.addr j.val ≠ a := by
        intro h
        rw [h] at ad
        have := j.isLt
        have := htL_le_23 l
        omega
      rw [initFrame _ (by rw [ad]; have := j.isLt; have := htL_le_23 l; omega) (hn _ (by decide)) (hn _ (by decide))]
      rw [plainDigit _ _ _ accept]; exact computed accept j
    have wots (j : Fin (htL l)) : nodeAt start (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * j.val)) = node129To128 (sig.wots j) :=
      (htReadNode seqMem _ (by have := j.isLt; have := sigPtrValid l; omega)).trans (sigWots j)
    have tops (j : Fin (htL l)) : (start.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2 := by
      rw [seqMem _ (by fin_cases l <;> decide)]
      exact sigTop j
    let calls := chainCalls l (plainLo l d.1) (plainHi l d.1 d.2) (htL l)
    obtain ⟨ends, chains, endsHead, endsFrame, endMask, endNodes⟩ :=
      chains_run answer (i + 1) first (plainLo l d.1) (plainHi l d.1 d.2) sig digits wots tops zero (htL l) (Nat.le_refl _)
    have afterEnds : HtFrame s ends := seqMem.trans (fun a h =>
      endsFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    let ic := i + 1 + calls
    let values := chainEndOn answer (i + 1) l treeIdx (plainLo l d.1) (plainHi l d.1 d.2) sig
    have data (j : Fin (htL l)) : nodeAt ends (endAddr j.val) = node129To128 (values j) :=
      (endNodes j).trans (if_pos j.isLt)
    obtain ⟨kz, cz, leafState, zkb, zcb, comp, leafHead, compMem⟩ := compress_run answer ic endsHead values data endMask
    let root := loNode (answer ic (reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) values))
    have aux : HtFrame s leafState := afterEnds.trans (fun a h => compMem a (by omega))
    have hH := htH_pos l
    have hHs := htH_small l
    obtain ⟨kx, cx, rootState, kxb, cxb, pathX, xmssHead, xmssMem⟩ :=
      xmss_steps answer (ic + 1) l (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l)
        root leafState leafHead (leafIndex_lt _ _) (authArea l).1 (authArea l).2 (htH l - 1) (Nat.sub_le _ _)
    let climber := xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) (authOn l sig d) root (htH l - 1)
    have agreePayload : leafState.getMem 0x10060 = BitVec.ofNat 64 (payloadC l d.1 d.2) :=
      (compMem 0x10060 (by decide)).trans ((endsFrame 0x10060 (by decide) (by decide) (by decide)).trans
        ((initFrame 0x10060 (by decide) (by decide) (by decide)).trans decodedPayload))
    have authAgree (j : Nat) (hj : j < htH l) :
        CarryAuth.read leafState (j+1) (authBase l + 16*j) = authOn l sig d j := by
      rw [authOn,dif_pos hj]
      have raw := (htReadNode aux (authBase l+16*j) (by have := (authArea l).2; omega)).trans (sigAuth ⟨j,hj⟩)
      change CarryAuth.merged (j+1) _ _ = _
      rw [agreePayload,raw]
      by_cases zero : j=0
      · subst j
        have hsame : (⟨0,hj⟩ : Fin (htH l)) = authZero l := rfl
        rw [hsame, fullAuth,Function.update_self]
        have hv := accept
        simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact CarryAuth.first_merged l _ _ hv.1.1.2 clear
      · have diff : (⟨j,hj⟩ : Fin (htH l)) ≠ authZero l := fun e => zero (congrArg Fin.val e)
        rw [fullAuth, Function.update_of_ne diff]
        simp [CarryAuth.merged, show ¬ j+1<2 by omega]
    have climbEq : xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun j => CarryAuth.read leafState (j+1) (authBase l+16*j)) root (htH l - 1) = climber :=
      xmssOn_congr answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) _ _ _ _
        (fun j hj => authAgree j (by omega))
    rw [climbEq] at pathX xmssHead
    let top := fun c => answer (ic + 1 + climber.calls) (topQuery l treeIdx sig d c)
    have result : out = finishTop climber top calls (compressBlocks l) := by
      unfold out layerOn
      change (if wotsValidC l d.1 d.2 then _ else _) = _
      rw [if_pos accept]
      rfl
    have stepsMax : calls ≤ 534 := (chainCalls_full _ _ _ (plainAccept _ _ _ accept)).trans_le (chainMax l)
    have cL := htL_le_23 l
    have blocksEq : compressBytes l / 64 = compressBlocks l := by fin_cases l <;> rfl
    have cbB : 6 ≤ compressBlocks l ∧ compressBlocks l ≤ 7 := by unfold compressBlocks; split <;> omega
    have path := (Trace.toV before).trans (VTrace.ordinary init ((Trace.toV chains).trans (comp.trans (Trace.toV pathX))))
    have mem : HtFrame s rootState := aux.trans (fun a ha => xmssMem a (by omega))
    obtain ⟨hs, hcalls, hcomps⟩ := finishTop_spec climber top calls (compressBlocks l)
    cases eq : climber.node with
    | none =>
      have nodeNone : out.node = none := by rw [result, finishTop_node, eq]; rfl
      have callsEq : out.calls = calls + 2 + climber.calls := by rw [result, hcalls, eq]; rfl
      have compsEq : out.comps = calls + 1 + compressBlocks l + climber.calls := by rw [result, hcomps, eq]; rfl
      rw [nodeNone, callsEq, compsEq]
      refine ⟨_, _, rootState, ?_, ?_, path.costs rfl rfl ?_ ?_, ?_, mem⟩
      · omega
      · omega
      · rw [blocksEq]; omega
      · omega
      · simpa only [eq] using xmssHead
    | some nd =>
      rw [eq] at xmssHead
      have hidx : htLeafIdx treeIdx l / 2 ^ (htH l - 1) < 2 := by
        have lt : htLeafIdx treeIdx l < 2 ^ htH l := by
          unfold htLeafIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have pw : 2 ^ htH l = 2 * 2 ^ (htH l - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [pw] at lt
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr lt
      have avail : (htLeafIdx treeIdx l / 2 ^ (htH l - 1) ^^^ 1) < xmssLevelCount (htN l) (htH l - 1 + 1 - 1) := by
        rw [Nat.add_sub_cancel, xmssLevelCount_pre_top]
        have h2 : htLeafIdx treeIdx l / 2 ^ (htH l - 1) = 0 ∨ htLeafIdx treeIdx l / 2 ^ (htH l - 1) = 1 := by
          revert hidx; generalize htLeafIdx treeIdx l / 2 ^ (htH l - 1) = q; omega
        rcases h2 with h2 | h2 <;> rw [h2] <;> decide
      have hptr : authBase l + 16 * (htH l - 1) + 16 ≤ 0x2000 := by have := (authArea l).2; omega
      obtain ⟨t1, stepTrace, head1, raw1, mem1⟩ := xmss_step answer (ic + 1 + climber.calls) xmssHead
        (by omega) (by omega) avail ((Nat.div_le_self _ _).trans_lt (leafIndex_lt _ _))
        (by have := (authArea l).1; omega) hptr
      have readEq : CarryAuth.read rootState (htH l - 1 + 1) (authBase l + 16 * (htH l - 1)) =
          authOn l sig d (htH l - 1) := by
        have frameNode : nodeAt rootState (BitVec.ofNat 64 (authBase l + 16 * (htH l - 1))) =
            nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * (htH l - 1))) :=
          htReadNode (fun a ha => xmssMem a (by omega)) _ (by omega)
        change CarryAuth.merged _ (rootState.getMem 0x10060) (nodeAt rootState _) = _
        rw [frameNode, xmssMem 0x10060 (by decide)]
        exact authAgree (htH l - 1) (by omega)
      rw [readEq] at head1 raw1
      have htop : xmssQuery l (htH l - 1 + 1) (htLeafIdx treeIdx l / 2 ^ (htH l - 1))
          (htTreeAddr treeIdx l) nd (authOn l sig d (htH l - 1)) = topQuery l treeIdx sig d nd := by
        unfold topQuery
        rw [show htH l - 1 + 1 = htH l by omega]
      rw [htop] at raw1
      obtain ⟨finish, fpc, src, dst, layerReg, treeReg, nd', same⟩ := xmss_finish (show XmssHead t1 l (htH l + 1) _ _ _ _ from by
        rw [show htH l + 1 = htH l - 1 + 1 + 1 by omega]; exact head1)
      let m := xmssExit.res.toState (xmssBranch.res.toState t1)
      let t := commitLayer.res.toState m
      have save : Steps image m 13 13 t := path_steps commitLayer trivial (pin_entry (init_entry m fpc) dst)
      have rawM : RawAt m 0x2200 (top nd) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [same]; exact raw1.w0
        · rw [same]; exact raw1.w1
        · rw [same]; exact raw1.w2
        · rw [same]; exact raw1.w3
      have doneFrame : HtFrame s t := mem.trans (fun a ha =>
        (result_frame_outside_constants commitLayer.res m 0x2240 0x2260 a (by omega) (by decide)).trans
          ((same a).trans (mem1 a (by omega))))
      have nodeSome : out.node = some (top nd) := by rw [result, finishTop_node, eq]; rfl
      have callsEq : out.calls = calls + 3 + climber.calls := by rw [result, hcalls, eq]; rfl
      have compsEq : out.comps = calls + 2 + compressBlocks l + climber.calls := by rw [result, hcomps, eq]; rfl
      rw [nodeSome, callsEq, compsEq]
      have full := path.trans (by
        rw [show i + (1 + 0 + (calls + (1 + climber.calls))) = ic + 1 + climber.calls by omega]
        exact (Trace.toV stepTrace).trans (VTrace.ofSteps (finish.trans save)))
      refine ⟨_, _, t, ?_, ?_, full.costs rfl rfl ?_ ?_, ⟨rfl, src, rfl, ?_, treeReg, ?_⟩, doneFrame⟩
      · split <;> omega
      · split <;> omega
      · rw [blocksEq]; omega
      · omega
      · change m.getReg .x8 + BitVec.ofNat 64 1 = _
        rw [layerReg, ofNat64_add]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · change m.getMem 0x2200 = _; exact rawM.w0
        · change m.getMem (0x2200 + 8) = _; exact rawM.w1
        · change m.getMem (0x2200 + 16) = _; exact rawM.w2
        · change m.getMem (0x2200 + 24) = _; exact rawM.w3
  · have outNone : out = ⟨none, 1, 1⟩ := by
      unfold out layerOn
      change (if wotsValidC l d.1 d.2 then _ else _) = _
      rw [if_neg accept]
    rw [outNone]
    exact ⟨_, _, checked, by omega, by omega, Trace.toV before, checkPc.trans (if_neg accept), checkKeep⟩

end ShrincsGolfCandidate.V3.VerifyHt
