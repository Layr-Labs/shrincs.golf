import ShrincsGolfCandidate.V3.CarryLeaf
import ShrincsGolfCandidate.V3.SpecCarryTop
import ShrincsGolfCandidate.V3.RvCommon

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

private def layerStart (l : Fin 4) : SymState :=
  { SymState.init with
      regs := RegFile.init.set .x3 (.c 0x2200)
      mem := [(⟨none, 0x2480⟩, .c (BitVec.ofNat 64 l.val))] }

private theorem layerStart_toState (s : MachineState) (l : Fin 4) (ho : s.getReg .x3 = 0x2200)
    (hp : s.pc = 0x1a38) (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val)) :
    (layerStart l).toState s 0x1a38 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact ho.symm
  · funext a
    change (if a = (0x2480 : Word) then BitVec.ofNat 64 l.val else s.getMem a) = s.getMem a
    split
    · rename_i he
      rw [he]
      exact hl.symm
    · rfl

shrincs_block htStart0 := pathRun {} Images.signImage 0x1bc8 95 0x1a38 (layerStart 0)
shrincs_block htStart1 := pathRun {} Images.signImage 0x1bc8 95 0x1a38 (layerStart 1)
shrincs_block htStart2 := pathRun {} Images.signImage 0x1bc8 95 0x1a38 (layerStart 2)
shrincs_block htStart3 := pathRun {} Images.signImage 0x1bc8 95 0x1a38 (layerStart 3)

private def htStartResult (l : Fin 4) : Result :=
  ![htStart0.res, htStart1.res, htStart2.res, htStart3.res] l

private theorem htStart_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1bc8 95 0x1a38 (layerStart l) = some (htStartResult l) := by
  fin_cases l
  · exact htStart0
  · exact htStart1
  · exact htStart2
  · exact htStart3

structure HtParams (l : Fin 4) (s : MachineState) (original : Bool := false) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  height : MemWord s 0x24a0 (BitVec.ofNat 64 (htH l))
  width : s.getReg .x19 = BitVec.ofNat 64 (htW l)
  widthMem : MemWord s 0x2490 (BitVec.ofNat 64 (htW l))
  chains : MemWord s 0x2498 (BitVec.ofNat 64 (htL l))
  lowChains : s.getReg .x21 = BitVec.ofNat 64 (htLLo l)
  highChains : s.getReg .x22 = BitVec.ofNat 64 (if original then htLHi l else htLHiC l)
  targetSum : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)
  counterLimit : s.getReg .x26 = BitVec.ofNat 64 (htGm l)
  sigPtr : MemWord s 0x24a8 (BitVec.ofNat 64 (htSignatureBase l))
  count : MemWord s 0x24e0 (BitVec.ofNat 64 (htN l))

structure PreReady (l : Fin 4) (tree : Word) (leaf : Nat) (child : BitVec 256)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1bc8
  params : HtParams l s true
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  childMem : MemRoot s 0x2240 child
  treeReg : s.getReg .x9 = tree
  treeMem : MemWord s 0x2478 tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)

structure WotsReady (l : Fin 4) (tree : Word) (leaf ctr target : Nat) (child : BitVec 256)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1bcc
  params : HtParams l s
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  childMem : MemRoot s 0x2240 child
  treeReg : s.getReg .x9 = tree
  treeMem : MemWord s 0x2478 tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  quotientRadix : MemWord s 0x10050 (BitVec.ofNat 64 (htR l))
  payloadLimit : MemWord s 0x10058 (BitVec.ofNat 64 (2^htP l))
  carry : (s.getMem 0x10060).toNat = target

private theorem htStart_params (l : Fin 4) (s : MachineState) :
    HtParams l ((htStartResult l).toState s) true := by
  fin_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem htStart_tree (l : Fin 4) (s : MachineState) :
    ((htStartResult l).toState s).getReg .x9 = (s.getMem 0x2478 >>> htH l) ∧
      MemWord ((htStartResult l).toState s) 0x2478 (s.getMem 0x2478 >>> htH l) := by
  fin_cases l <;> exact ⟨rfl, rfl⟩

private theorem htStart_leaf (l : Fin 4) (s : MachineState) :
    let w := s.getMem 0x2478 &&& BitVec.ofNat 64 (2 ^ htH l - 1)
    MemWord ((htStartResult l).toState s) 0x2488 w := by
  fin_cases l <;> rfl

private theorem htStart_pc (l : Fin 4) (s : MachineState) :
    ((htStartResult l).toState s).pc = 0x1bc8 := by
  fin_cases l <;> rfl

/-- Load the layer parameters, split off the current leaf index, and initialize WOTS grinding. -/
theorem startLayer (l : Fin 4) (idx : Fin HT_TOTAL_TREES) (child : BitVec 256) (s : MachineState)
    (hp : s.pc = 0x1a38)
    (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val))
    (ht : MemWord s 0x2478 (BitVec.ofNat 64 (idx.val / 2 ^ R2a.Spec.layerShift l)))
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hc : MemRoot s 0x2240 child) :
    ∃ (t : MachineState) (c : Cost), Steps Images.signImage s c.steps c.cycles t ∧ c.Fits 95 95 0 0 ∧
      PreReady l (R2a.Spec.htTreeAddr idx.val l) (R2a.Spec.htLeafIdx idx.val l) child t ∧
      Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24e8) := by
  let t := (htStartResult l).toState s
  have hobl : (htStartResult l).obligs s := by fin_cases l <;> trivial
  have hr := (pathRun_sound {} Images.signImage 0x1bc8 s _ _ _ _ (htStart_checked l)
    ((Oblig.all_iff s _).mp hobl)).1
  rw [layerStart_toState s l ho hp hl] at hr
  have hb : idx.val / 2 ^ R2a.Spec.layerShift l < 2 ^ 64 :=
    (Nat.div_le_self _ _).trans_lt (idx.isLt.trans (by decide))
  have htree : s.getMem 0x2478 >>> htH l = R2a.Spec.htTreeAddr idx.val l := by
    rw [show s.getMem 0x2478 = _ from ht, word_ushift_ofNat _ _ hb,
      Nat.div_div_eq_div_mul, ← pow_add]
    rfl
  have hleaf : s.getMem 0x2478 &&& BitVec.ofNat 64 (2 ^ htH l - 1) =
      BitVec.ofNat 64 (R2a.Spec.htLeafIdx idx.val l) := by
    rw [show s.getMem 0x2478 = _ from ht]
    exact htLeafWord _ hb _ (by fin_cases l <;> decide)
  have hc' : MemRoot t 0x2240 child := by
    fin_cases l <;> exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hi' : t.getReg .x31 = 0x2000 := by fin_cases l <;> exact hi
  have ho' : t.getReg .x3 = 0x2200 := by fin_cases l <;> rfl
  have htree' := htStart_tree l s
  have hleaf' := htStart_leaf l s
  dsimp only at hleaf'
  rw [htree] at htree'
  rw [hleaf] at hleaf'
  have hf : Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24e8) := by
    apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel
  exact ⟨t, ⟨(htStartResult l).steps, (htStartResult l).cycles, 0, 0⟩, hr,
    by fin_cases l <;> decide, ⟨htStart_pc l s, htStart_params l s, hi', ho', hc',
      htree'.1, htree'.2, hleaf'⟩, hf⟩


private def inputStart (l : Fin 4) := RvCommon.pin (RvCommon.pin SymState.init .x8 (BitVec.ofNat 64 l.val)) .x3 0x2200

shrincs_block preSibling0 := pathRun {} Images.signImage 0x1ca8 70 0x1bc8 (inputStart 0)
shrincs_block preSibling1 := pathRun {} Images.signImage 0x1ca8 70 0x1bc8 (inputStart 1)
shrincs_block preSibling2 := pathRun {} Images.signImage 0x1ca8 70 0x1bc8 (inputStart 2)
shrincs_block preSibling3 := pathRun {} Images.signImage 0x1ca8 70 0x1bc8 (inputStart 3)

private def preResult : Fin 4 → Result := ![preSibling0.res,preSibling1.res,preSibling2.res,preSibling3.res]
private theorem pre_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1ca8 70 0x1bc8 (inputStart l) = some (preResult l) := by
  fin_cases l
  · exact preSibling0
  · exact preSibling1
  · exact preSibling2
  · exact preSibling3

shrincs_block afterSibling := pathRun {} Images.signImage 0x1bcc 22 0x20a4 (RvCommon.pin SymState.init .x3 0x2200)

theorem firstSibling (h : Hash) (seed : Node) (l : Fin 4) (tree : Word) (lf : Nat) (hl : lf < htN l) :
    R2a.Spec.xmssAuthF h seed l tree lf (R2a.Spec.authZero l) = R2a.Spec.xmssNodeF h seed l tree 0 (lf ^^^ 1) := by
  simp only [R2a.Spec.xmssAuthF,R2a.Spec.authZero,Nat.pow_zero,Nat.div_one,R2a.Spec.xmssLevelCount,
    siblingInLayer l lf hl,if_true]

def preWrites (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d8) ∨ a=0x24c8 ∨
    (0x3800 ≤ a ∧ a < 0x3970) ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨ (0x10000 ≤ a ∧ a < 0x10068)

private instance : DecidablePred preWrites := fun a => by unfold preWrites; infer_instance

private def savedReg : Fin 9 → Reg := ![.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

private theorem pre_frame (s : MachineState) (l : Fin 4) :
    Frame s ((preResult l).toState s) (fun a =>
       (0x2320 ≤ a ∧ a < 0x23d8) ∨ (0x10000 ≤ a ∧ a < 0x10060)) := by
  apply Frame.of_constant_writes
  fin_cases l <;> decide +kernel

/-- Build the level-0 sibling of the signed leaf, store it, derive the carry target from it, and
initialize WOTS grinding. -/
theorem prepass (h : Hash) (l : Fin 4) (tree : Word) (lf : Nat) (seed : Node) (child : BitVec 256)
    (s : MachineState) (hs : PreReady l tree lf child s) (hl : lf < htN l) (hk : MemNode s 0 seed) :
    ∃ t c, Segment h s t c ∧ c.Fits 100000 400000 (htW l * htL l + htCB l) (htW l * htL l + 1) ∧
      WotsReady l tree lf 0 (R2a.Spec.htTargetF h seed l tree lf) child t ∧
      MemNode t (0x5000 + 16 * (lf ^^^ 1)) (R2a.Spec.xmssNodeF h seed l tree 0 (lf ^^^ 1)) ∧
      Frame s t preWrites := by
  let v := (preResult l).toState s
  let sib := lf ^^^ 1
  let node := R2a.Spec.xmssNodeF h seed l tree 0 sib
  have hsb := siblingInLayer l lf hl
  have small := (htLeafCount_le l).trans_lt (by decide : 1024 < 2^64)
  have leafR : v.getReg .x18 = BitVec.ofNat 64 sib := by
    have e : v.getReg .x18 = (s.getMem 0x2488 ^^^ 1) := by fin_cases l <;> rfl
    rw [e, show s.getMem 0x2488 = _ from hs.leafMem]
    exact word_xor_ofNat lf 1 (hl.trans small) (by decide)
  have ready : XmssLeavesReady l tree sib 1024 v := by
    refine ⟨?_,?_,?_,leafR,?_,?_,?_,?_,?_,?_⟩ <;> fin_cases l <;>
      first | rfl | exact hs.treeReg | exact hs.params.count | exact hs.params.widthMem |
        exact hs.params.chains | exact hs.inputBase | exact hs.outputBase
  have first : Steps Images.signImage s (preResult l).steps (preResult l).cycles v :=
    RvCommon.path_steps (pre_checked l) (by fin_cases l <;> trivial)
      (RvCommon.pin_entry (RvCommon.pin_entry (RvCommon.init_entry s hs.pc) hs.params.layer) hs.outputBase)
  have prep := pre_frame s l
  have anyDigit (i : Nat) (_ : i < htL l) :
      MemWord v (0x2320+8*i) (BitVec.ofNat 64 (v.getMem (BitVec.ofNat 64 (0x2320+8*i))).toNat) :=
    ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have bounds := htSignature_bounds l
  have line : htSignatureBase l + 16 * htL l ≤ 0xbe0 := by have := bounds.2.2; omega
  have separate : sib ≠ 1024 := (hsb.trans_le (htLeafCount_le l)).ne
  have notSkipped : sib ≠ 1024 ^^^ 1 := by
    have hx : (1024 : Nat) ^^^ 1 = 1025 := by decide
    have := hsb.trans_le (htLeafCount_le l)
    omega
  obtain ⟨u,c,run,cost,post,temp,leafNode,_,mid⟩ :=
    xmssLeafCore h v l tree sib 1024 (htSignatureBase l) seed
      (fun i => (v.getMem (BitVec.ofNat 64 (0x2320+8*i))).toNat) ready hsb (by decide) notSkipped
      (prep.node (by decide) (by decide) (by decide) hk) anyDigit
      ((prep _ (by decide) (by decide)).trans hs.params.sigPtr)
      (fun eq => (separate eq).elim) bounds.1 bounds.2.1 line (fun eq => (separate eq).elim)
  let r := routeState u
  have route := route_steps u post.pc
  have rpc : r.pc = 0x20a4 := (route_pc u 1024 (by decide) post.targetReg).trans (if_pos rfl)
  let out := afterSibling.res.toState r
  have finish : Steps Images.signImage r 18 18 out :=
    RvCommon.path_steps afterSibling trivial (RvCommon.pin_entry (RvCommon.init_entry r rpc) post.outputBase)
  have smallMid : Frame v u (fun a => (0x2000 ≤ a ∧ a < 0x2220) ∨ a=0x24c8 ∨
      (0x3800 ≤ a ∧ a < 0x3970) ∨ (0x5000 ≤ a ∧ a < 0x9000)) := by
    apply mid.weaken
    intro a ha
    have sb : sib < 1024 := hsb.trans_le (htLeafCount_le l)
    unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites at ha
    omega
  have hold (i : Fin 9) :
      r.getMem (BitVec.ofNat 64 (0x10000+8*i.val)) = s.getReg (savedReg i) := by
    have hi := i.isLt
    have e := smallMid (0x10000+8*i.val) (by omega) (by omega)
    change u.getMem _ = _
    rw [e]
    fin_cases l <;> fin_cases i <;> rfl
  have qR : MemWord r 0x10050 (BitVec.ofNat 64 (htR l)) := by
    refine (smallMid _ (by decide) (by decide)).trans ?_
    fin_cases l <;> rfl
  have pLim : MemWord r 0x10058 (BitVec.ofNat 64 (2^htP l)) := by
    refine (smallMid _ (by decide) (by decide)).trans ?_
    fin_cases l <;> rfl
  have frame : Frame s out preWrites := by
    have last : Frame r out (fun a => a=0x10060) := Frame.of_constant_writes _ _ _ (by decide +kernel)
    exact ((prep.weaken (by intro a ha; unfold preWrites; omega)).trans
      (smallMid.weaken (by intro a ha; unfold preWrites; omega))).trans
      (last.weaken (by intro a ha; unfold preWrites; omega))
  have restore (a : Nat) (small : a < 2^64) (away : ¬preWrites a) {w : Word} (prior : MemWord s a w) :
      MemWord out a w := (frame a small away).trans prior
  have cap : out.getReg .x22 = BitVec.ofNat 64 (htLHiC l) := by
    change r.getMem 0x10018 + (-1 : Word) = _
    rw [show r.getMem 0x10018 = s.getReg .x22 from hold 3, hs.params.highChains]
    fin_cases l <;> rfl
  have params : HtParams l out :=
    ⟨post.layer,restore _ (by decide) (by decide) hs.params.height,
     (hold 0).trans hs.params.width,restore _ (by decide) (by decide) hs.params.widthMem,
     restore _ (by decide) (by decide) hs.params.chains,(hold 2).trans hs.params.lowChains,
     cap,(hold 6).trans hs.params.targetSum,(hold 7).trans hs.params.counterLimit,
     restore _ (by decide) (by decide) hs.params.sigPtr,restore _ (by decide) (by decide) hs.params.count⟩
  have payload : MemWord out 0x10060 (BitVec.ofNat 64 (R2a.Spec.htTargetF h seed l tree lf)) := by
    change (r.getMem 0x2200 &&& (r.getMem 0x10058 + (-1 : Word))) = _
    have value : r.getMem 0x2200 = node.1 := temp
    rw [value,show r.getMem 0x10058 = _ from pLim]
    unfold R2a.Spec.htTargetF
    rw [firstSibling _ _ _ _ _ hl]
    have mask : BitVec.ofNat 64 (2^htP l) + (-1 : Word) = BitVec.ofNat 64 (2^htP l-1) := by fin_cases l <;> rfl
    rw [mask]
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,R2a.Spec.carryTarget] using htLeafWord node.1.toNat node.1.isLt (htP l) (by fin_cases l <;> decide)
  have sibNode : MemNode out (0x5000 + 16 * sib) node := by
    have hb : 0x5000 + 16 * sib + 8 < 0x9000 := by
      have := hsb.trans_le (htLeafCount_le l)
      omega
    have last : Frame r out (fun a => a=0x10060) := Frame.of_constant_writes _ _ _ (by decide +kernel)
    exact last.node (hb.trans (by decide)) (by omega) (by omega) leafNode
  refine ⟨out,_,(((Segment.ordinary h first).trans run).trans (Segment.ordinary h route)).trans
    (Segment.ordinary h finish),?_,⟨rfl,params,post.inputBase,rfl,
    R2aSigner.Frame.root frame (by decide) (by decide) (by decide) (by decide) (by decide) hs.childMem,post.treeReg,
    restore _ (by decide) (by decide) hs.treeMem,restore _ (by decide) (by decide) hs.leafMem,
    rfl,?_,?_,?_⟩,sibNode,frame⟩
  · have ps : (preResult l).steps ≤ 70 := by fin_cases l <;> decide
    have py : (preResult l).cycles ≤ 70 := by fin_cases l <;> decide
    have cc : (xmssLeafCost l).steps ≤ 98000 ∧ (xmssLeafCost l).cycles ≤ 399000 := by fin_cases l <;> decide
    rcases cost with ⟨ks,cs,bs,qs⟩
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [Cost.add,xmssLeafCost] at * <;> omega
  · exact qR
  · exact pLim
  · rw [show out.getMem 0x10060 = _ from payload]
    apply word_toNat_of_lt
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (by fin_cases l <;> decide)

end ShrincsGolfCandidate.V3.SignHtRefinement
