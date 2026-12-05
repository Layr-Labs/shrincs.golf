import ShrincsGolfCandidate.V3.CarryStore

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

/-- Entry state of hypertree layer `layer`: `child` is the raw 256-bit root signed by this layer
(the BGS root for layer 0, the previous layer's top-merge answer otherwise). -/
structure HtLayerInput (layer : Nat) (addr : Word) (seed : Node) (child : BitVec 256) (s : MachineState) :
    Prop where
  pc : s.pc = 0x1a38
  layerMem : MemWord s 0x2480 (BitVec.ofNat 64 layer)
  addressMem : MemWord s 0x2478 addr
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  seedMem : MemNode s 0 seed
  childMem : MemRoot s 0x2240 child


def htTrials (h : Hash) (seed : Node) (idx : Nat) (l : Fin 4) (child : BitVec 256) : Nat :=
  R2a.Spec.findCtrSteps (R2a.Spec.wotsGrindF h seed idx l child) (htGm l + 1) 0

/-- Compressions of the prepass (the level-0 sibling leaf of the signed leaf). -/
def extraBlocks (l : Fin 4) : Nat := htW l * htL l + htCB l
/-- Hash calls of the prepass. -/
def extraCalls (l : Fin 4) : Nat := htW l * htL l + 1

def layerWrites (l : Fin 4) (a : Nat) : Prop :=
  layerBodyWrites l a ∨ (0x2478 ≤ a ∧ a < 0x24e8) ∨ (0x10000 ≤ a ∧ a < 0x10068)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem htLayer_steps (h : Hash) (s : MachineState) (idx : Fin HT_TOTAL_TREES) (l : Fin 4)
    (seed : Node) (child : BitVec 256)
    (hs : HtLayerInput l.val (BitVec.ofNat 64 (idx.val / 2^R2a.Spec.layerShift l)) seed child s)
    (htop : wotsTopWord s l = 0) :
    let tries := htTrials h seed idx.val l child
    ∃ t c, Segment h s t c ∧ Frame s t (layerWrites l) ∧
      match R2a.Spec.v3SignHtLayerF h seed idx.val l child with
      | none => t.pc = 0x1c74 ∧ c.Fits (100095 + 270*tries) (400095 + 560*tries)
          (extraBlocks l + tries) (extraCalls l + tries)
      | some (ls,root) => HtLayerInput (l.val+1) (R2a.Spec.htTreeAddr idx.val l) seed root t ∧
          HtLayerStored l ls t ∧ c.Fits (100095 + 270*tries + 70000013) (400095 + 560*tries + 250000013)
            (extraBlocks l+tries+htDetBlocks l) (extraCalls l+tries+htDetCalls l) := by
  let lf := R2a.Spec.htLeafIdx idx.val l
  let ta := R2a.Spec.htTreeAddr idx.val l
  let target := R2a.Spec.htTargetF h seed l ta lf
  have within : lf < htN l := R2a.Spec.htLeafIdx_lt_htN idx l
  have small := (within.trans_le (htLeafCount_le l)).trans (by decide : 1024 < 4096)
  obtain ⟨a,ca,runA,costA,ha,fa⟩ :=
    startLayer l idx child s hs.pc hs.layerMem hs.addressMem hs.inputBase hs.outputBase hs.childMem
  have first : Segment h s a ca := by
    obtain ⟨k,c,b,q⟩ := ca
    rcases costA with ⟨_,_,rfl,rfl⟩
    exact Segment.ordinary h runA
  have bounds := htSignature_bounds l
  have li := l.isLt
  have seedA := fa.node (by decide) (by decide) (by decide) hs.seedMem
  obtain ⟨b,cb,runB,costB,hb,sibB,fb⟩ := prepass h l ta lf seed child a ha within seedA
  obtain ⟨v,cv,runV,costV,fv,hv⟩ := wotsGrind h l ta lf target child b small hb
  have frame : Frame s v (layerWrites l) :=
    ((fa.weaken (by intro j e; unfold layerWrites; omega)).trans
      (fb.weaken (by intro j e; unfold preWrites at e; unfold layerWrites layerBodyWrites; omega))).trans
      (fv.weaken (by intro j e; unfold layerWrites layerBodyWrites; omega))
  have before := (first.trans runB).trans runV
  have work := (costA.add costB).add costV
  have count_eq : R2a.Spec.findCtrSteps (wotsTrialAccept h l ta lf child target) (htGm l+1) 0 =
      htTrials h seed idx.val l child := rfl
  rw [count_eq] at work
  have rootSeed : MemNode v 0 seed := frame.node (by decide)
    (by unfold layerWrites layerBodyWrites; omega) (by unfold layerWrites layerBodyWrites; omega) hs.seedMem
  have maskV : wotsTopWord v l = 0 := by
    have bd : 0x2410+8*l.val < 2^64 := by omega
    exact (fv _ bd (by omega)).trans ((fb _ bd (by unfold preWrites; omega)).trans
      ((fa _ bd (by omega)).trans htop))
  have treeV : MemWord v 0x2478 ta := (fv _ (by decide) (by decide)).trans hb.treeMem
  have sibV : MemNode v (0x5000 + 16 * (lf ^^^ 1)) (R2a.Spec.xmssNodeF h seed l ta 0 (lf ^^^ 1)) := by
    have hsb := siblingInLayer l lf within
    have hn := htLeafCount_le l
    have hb' : 0x5000 + 16 * (lf ^^^ 1) + 8 < 0x9000 := by omega
    exact fv.node (hb'.trans (by decide)) (by omega) (by omega) sibB
  cases eq : R2a.Spec.findWotsCtrF h l lf ta child target with
  | none =>
    have pc : v.pc=0x1c74 := by simpa only [eq] using hv
    have spec : R2a.Spec.v3SignHtLayerF h seed idx.val l child = none := by
      unfold R2a.Spec.v3SignHtLayerF
      change (R2a.Spec.findWotsCtrF h l lf ta child target >>= _) = none
      rw [eq]; rfl
    refine ⟨v,_,before,frame,?_⟩
    rw [spec]
    exact ⟨pc,by simpa only [extraBlocks,extraCalls,Nat.zero_add,Nat.reduceAdd] using work⟩
  | some ctr =>
    have found : WotsFound h l ta lf ctr child v := by simpa only [eq] using hv
    let aDig := h (reqWotsDigest l.val lf ctr ta child)
    let ws := fun j : Fin (htL l) => R2a.Spec.wotsChainF h l lf j.val ta (R2a.Spec.wotsSkF h seed l ta lf j.val)
      0 (extractDigitC l (loNode aDig).1 (loNode aDig).2 j)
    let raw : R2a.Spec.HtLayerSig l := ⟨ws,R2a.Spec.xmssAuthF h seed l ta lf,BitVec.ofNat (htCtrBits l) ctr⟩
    obtain ⟨t,ct,runT,costT,pcT,layerT,rootT,srcT,dstT,storedT,frameT⟩ :=
      xmssBuildRaw h v l ta lf ctr child seed found within rootSeed maskV sibV
    have high : MemWord t 0x10058 (BitVec.ofNat 64 (2^htP l)) :=
      (frameT _ (by decide) (by unfold layerBodyWrites; omega)).trans found.payloadLimit
    have ptr : MemWord t 0x24a8 (BitVec.ofNat 64 (htSignatureBase l)) :=
      (frameT _ (by decide) (by unfold layerBodyWrites; omega)).trans found.params.sigPtr
    have count : MemWord t 0x2498 (BitVec.ofNat 64 (htL l)) :=
      (frameT _ (by decide) (by unfold layerBodyWrites; omega)).trans found.params.chains
    obtain ⟨steps,pc,stored,clearFrame⟩ := clearSibling_steps t l raw pcT dstT storedT ptr count high
    let out := clearSibling.res.toState t
    have hpos : 0 < htH l := by fin_cases l <;> decide
    have finalFrame : Frame v out (layerBodyWrites l) := frameT.trans (clearFrame.weaken
      (by intro j e; unfold layerBodyWrites; omega))
    have cClear : (⟨12,12,0,0⟩ : Cost).Fits 13 13 0 0 := by decide
    have doneCost := (work.add costT).add cClear
    have spec : R2a.Spec.v3SignHtLayerF h seed idx.val l child = some (clearedSig l raw,R2a.Spec.xmssRootF h seed l ta) := by
      unfold R2a.Spec.v3SignHtLayerF
      change (R2a.Spec.findWotsCtrF h l lf ta child target >>= _) = _
      rw [eq]; rfl
    refine ⟨out,_,(before.trans runT).trans (Segment.ordinary h steps),
        frame.trans (finalFrame.weaken (fun j e => Or.inl e)),?_⟩
    rw [spec]
    refine ⟨⟨pc,(clearFrame _ (by decide) (by omega)).trans layerT,
      (finalFrame 0x2478 (by decide) (by unfold layerBodyWrites; omega)).trans treeV,
      srcT,rfl,finalFrame.node (by decide) (by unfold layerBodyWrites; omega)
        (by unfold layerBodyWrites; omega) rootSeed,
      R2aSigner.Frame.root clearFrame (by decide) (by omega) (by omega) (by omega) (by omega) rootT⟩,stored,?_⟩
    simpa only [extraBlocks,extraCalls,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using doneCost

shrincs_block htDone := pathRun {} Images.signImage 0x2338 5 0x1a38
  { SymState.init with
      regs := RegFile.init.set .x3 (.c 0x2200)
      mem := [(⟨none, 0x2480⟩, .c 4)] }

/-- Exit the hypertree loop after its fourth layer. -/
theorem htDone_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x1a38)
    (hl : MemWord s 0x2480 4) (ho : s.getReg .x3 = 0x2200) :
    let t := htDone.res.toState s
    Segment h s t ⟨3, 3, 0, 0⟩ ∧ t.pc = 0x2338 ∧ Frame s t (fun _ => False) := by
  have he : ({ SymState.init with
      regs := RegFile.init.set .x3 (.c 0x2200)
      mem := [(⟨none, 0x2480⟩, .c 4)] } : SymState).toState s 0x1a38 = s := by
    rw [← hp]
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact ho.symm
    · funext a
      change (if a = 0x2480 then 4 else s.getMem a) = s.getMem a
      split
      · rename_i h
        rw [h]
        exact hl.symm
      · rfl
  have hrun := (pathRun_sound {} Images.signImage 0x2338 s _ _ _ _ htDone
    ((Oblig.all_iff s _).mp trivial)).1
  rw [he] at hrun
  refine ⟨Segment.ordinary h hrun, rfl, ?_⟩
  intro j hj _
  change (if BitVec.ofNat 64 j = 0x2480 then 4 else s.getMem (BitVec.ofNat 64 j)) = _
  split
  · rename_i h
    rw [h]
    exact hl.symm
  · rfl

end ShrincsGolfCandidate.V3.SignHtRefinement
