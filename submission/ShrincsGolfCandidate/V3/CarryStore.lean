import ShrincsGolfCandidate.V3.CarryGrind

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

/-- Save the accepted WOTS counter and initialize XMSS leaf generation. -/
theorem xmssInit_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child : BitVec 256) (hs : WotsFound h l tree target ctr child s) :
    let t := (xmssInitResult l).toState s
    Steps Images.signImage s 10 10 t ∧ XmssLeavesReady l tree 0 target t ∧
      MemWord t (0x23e0 + 8 * l.val) (BitVec.ofNat 64 ctr) ∧
      Frame s t (fun a => a = 0x23e0 + 8 * l.val) := by
  have hob : (xmssInitResult l).obligs s := by fin_cases l <;> trivial
  have hstep := (pathRun_sound {} Images.signImage 0x1ca8 s _ _ _ _ (xmssInit_checked l)
    ((Oblig.all_iff s _).mp hob)).1
  rw [xmssInit_state l s hs.pc hs.params.layer hs.outputBase] at hstep
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases l <;> exact hstep
  · fin_cases l <;> exact ⟨rfl, rfl, hs.treeReg, rfl, hs.params.count, hs.leafMem,
      hs.params.widthMem, hs.params.chains, hs.inputBase, rfl⟩
  · fin_cases l <;> exact hs.counter
  · apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel

/-- Finish one accepted hypertree layer and advance the machine to its next layer. -/
theorem xmssBuildRaw (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child : BitVec 256) (seed : Node) (hs : WotsFound h l tree target ctr child s)
    (htarget : target < htN l) (hk : MemNode s 0 seed) (htop : wotsTopWord s l = 0)
    (hsib : MemNode s (0x5000 + 16 * (target ^^^ 1)) (R2a.Spec.xmssNodeF h seed l tree 0 (target ^^^ 1))) :
    let ans := h (reqWotsDigest l.val target ctr tree child)
    let wots := fun j : Fin (htL l) => R2a.Spec.wotsChainF h l target j.val tree (R2a.Spec.wotsSkF h seed l tree target j.val) 0
      (extractDigitC l (loNode ans).1 (loNode ans).2 j)
    let sig : R2a.Spec.HtLayerSig l :=
      ⟨wots, R2a.Spec.xmssAuthF h seed l tree target, BitVec.ofNat (htCtrBits l) ctr⟩
    ∃ t c, Segment h s t c ∧ c.Fits 70000000 250000000 (htDetBlocks l) (htDetCalls l) ∧
      t.pc = 0x1b88 ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      MemRoot t 0x2240 (R2a.Spec.xmssRootF h seed l tree) ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      HtLayerStored l sig t ∧ Frame s t (layerBodyWrites l) := by
  let ans := h (reqWotsDigest l.val target ctr tree child)
  let digit := fun i => if hi : i < htL l then extractDigitC l (loNode ans).1 (loNode ans).2 ⟨i, hi⟩ else 0
  let sig := htSignatureBase l
  let auth := sig + 16 * htL l
  let u := (xmssInitResult l).toState s
  obtain ⟨hu, hr, hctr, hfu⟩ := xmssInit_steps h s l tree target ctr child hs
  have hb := htSignature_bounds l
  have hL := htL_le_23 l
  have hpos := l.isLt
  have htopN : 0x2410 + 8 * l.val < 0x2430 := by omega
  have hctrN : 0x23e0 + 8 * l.val < 0x2400 := by omega
  have hsg : MemWord u 0x24a8 (BitVec.ofNat 64 sig) := (hfu 0x24a8 (by decide) (by omega)).trans hs.params.sigPtr
  have hchain : MemWord u 0x2498 (BitVec.ofNat 64 (htL l)) := (hfu 0x2498 (by decide) (by omega)).trans hs.params.chains
  have hk' : MemNode u 0 seed := hfu.node (by decide) (by omega) (by omega) hk
  have htop' : wotsTopWord u l = 0 := (hfu _ (htopN.trans (by decide)) (by omega)).trans htop
  have hdigits (i : Nat) (hi : i < htL l) : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) := by
    rw [show digit i = _ from dif_pos hi]
    have haddr : 0x2320 + 8 * i < 0x23d8 := by omega
    exact (hfu _ (haddr.trans (by decide)) (by omega)).trans (hs.digits ⟨i, hi⟩)
  have hcap (i : Nat) (hi : i < htL l) : digit i ≤ htW l - 1 := by
    have hlt := extractDigitC_lt l (loNode ans).1 (loNode ans).2 hs.valid ⟨i, hi⟩
    have hd : digit i = _ := dif_pos hi
    rw [hd]
    omega
  have hspan : auth + 16 * htH l ≤ 0xbe0 := by dsimp [auth, sig]; omega
  have hspan' : sig + 16 * htL l ≤ 0xbe0 := by dsimp [auth] at hspan; omega
  have hsibU : MemNode u (0x5000 + 16 * (target ^^^ 1)) (R2a.Spec.xmssNodeF h seed l tree 0 (target ^^^ 1)) := by
    have hsb := siblingInLayer l target htarget
    have hn := htLeafCount_le l
    have hb' : 0x5000 + 16 * (target ^^^ 1) + 8 < 0x9000 := by omega
    exact hfu.node (hb'.trans (by decide)) (by omega) (by omega) hsib
  obtain ⟨v, cv, huv, hcv, hpv, hv, hrows, hsave, hfv⟩ :=
    xmssLeaves h u l tree target sig seed digit hr htarget hk' hdigits hsg hchain hcap
      hb.1 hb.2.1 hspan' htop' hsibU
  obtain ⟨w, cw, hvw, hcw, hpw, hwl, hwi, hwo, hroot, hauth, hfw⟩ :=
    xmssLevels h seed l tree auth target htarget hspan (by dsimp [auth]; omega)
      (htH l) 0 v (Nat.zero_add _) hpv (by simpa only [R2a.Spec.xmssLevelCount, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, auth] using hv) hrows
      (fun h0 => absurd h0 (by have := R2a.Spec.htH_pos l; omega))
  let t := xmssFinish.res.toState w
  obtain ⟨hwt, hpt, htRoot, htLayer, hti, hto, hft⟩ := xmssFinish_steps hpw hwl hwi hwo hroot
  have hf₁ : Frame s u (layerBodyWrites l) := hfu.weaken (fun a h => by unfold layerBodyWrites; omega)
  have hf₂ : Frame u v (layerBodyWrites l) := hfv.weaken (fun a h => by
    unfold xmssRowsWrites at h
    unfold layerBodyWrites
    dsimp [sig] at h
    omega)
  have hf₃ : Frame v t (layerBodyWrites l) :=
    (hfw.weaken (fun a h => by
      unfold layerBodyWrites
      unfold wotsScratch at h
      dsimp [auth, sig] at h
      omega)).trans (hft.weaken (fun a h => by unfold layerBodyWrites; omega))
  refine ⟨t, _, (((Segment.ordinary h hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    hpt, htLayer, htRoot, hti, hto, ?_, (hf₁.trans hf₂).trans hf₃⟩
  · have hc := htBodyCost l
    have ha := hcv.1
    have hb := hcv.2.1
    have hw := hcw.1
    have hw' := hcw.2.1
    change cw.steps ≤ 33 * htH l + 46 * (htN l - 1) + 2 at hw
    change cw.cycles ≤ 33 * htH l + 178 * (htN l - 1) + 2 at hw'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 10 + cv.steps + cw.steps + 12 ≤ _
      omega
    · change 10 + cv.cycles + cw.cycles + 12 ≤ _
      omega
    · change 0 + cv.blocks + cw.blocks + 0 = _
      rw [hcv.2.2.1, hcw.2.2.1]
      simpa only [Nat.zero_add, Nat.add_zero, R2a.Spec.xmssLevelCount] using hc.2.2.1
    · change 0 + cv.calls + cw.calls + 0 = _
      rw [hcv.2.2.2, hcw.2.2.2]
      simpa only [Nat.zero_add, Nat.add_zero, R2a.Spec.xmssLevelCount] using hc.2.2.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have hlast : sig + 16 * i.val + 8 < 0xbe0 := by dsimp [auth] at hspan; omega
      have hs' := hft.node (hlast.trans (by decide)) (by omega) (by omega)
        (hfw.node (hlast.trans (by decide)) (by unfold wotsScratch; dsimp [auth]; omega)
          (by unfold wotsScratch; dsimp [auth]; omega) (hsave.low i))
      simpa only [wotsSavedNode, digit, dif_pos hi, sig] using hs'
    · intro i
      have hi := i.isLt
      have hb : auth + 16 * i.val + 8 < 0xbe0 := by omega
      exact hft.node (hb.trans (by decide)) (by omega) (by omega) (hauth i (by omega))
    · have htop := hsave.top
      rw [wotsTopMask_encode] at htop
      have hh := (hft _ (htopN.trans (by decide)) (by omega)).trans
        ((hfw _ (htopN.trans (by decide)) (by unfold wotsScratch; omega)).trans htop)
      change wotsTopWord t l = _ at hh
      have hbits : (fun i : Fin (htL l) => (wotsSavedNode h l tree seed target digit i).2.2) =
          fun i => (R2a.Spec.wotsChainF h l target i.val tree (R2a.Spec.wotsSkF h seed l tree target i.val) 0
            (extractDigitC l (loNode ans).1 (loNode ans).2 i)).2.2 := by
        funext i
        simp only [wotsSavedNode, digit, dif_pos i.isLt]
      rwa [hbits] at hh
    · rw [htCtr_ofNat l ctr hs.withinLimit]
      exact (hft _ (hctrN.trans (by decide)) (by omega)).trans
        ((hfw _ (hctrN.trans (by decide)) (by unfold wotsScratch; omega)).trans
          ((hfv _ (hctrN.trans (by decide)) (by unfold xmssRowsWrites; omega)).trans hctr))


def clearedSig (l : Fin 4) (sig : R2a.Spec.HtLayerSig l) : R2a.Spec.HtLayerSig l :=
  {sig with auth := Function.update sig.auth (R2a.Spec.authZero l) (R2a.Spec.carryClear l (sig.auth (R2a.Spec.authZero l)))}

private theorem clearWord (l : Fin 4) (x : Word) :
    x &&& (-BitVec.ofNat 64 (2^htP l)) = BitVec.ofNat 64 (x.toNat / 2^htP l * 2^htP l) := by
  have shift : ((x >>> htP l) <<< htP l) = BitVec.ofNat 64 (x.toNat / 2^htP l * 2^htP l) := by
    have e := word_shiftNat (x >>> htP l).toNat (htP l)
    calc
      _ = BitVec.ofNat 64 ((x >>> htP l).toNat * 2^htP l) := by
        simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using e
      _ = _ := by rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rw [← shift]
  fin_cases l <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge,htP,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,Nat.reduceLeDiff,
      decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
      Bool.and_true,Bool.and_false] <;> first | rfl | (cases x.getLsbD _ <;> rfl)

shrincs_block clearSibling := pathRun {} Images.signImage 0x1a38 17 0x1b88 gpBase

theorem clearSibling_steps (s : MachineState) (l : Fin 4) (sig : R2a.Spec.HtLayerSig l)
    (pc : s.pc = 0x1b88) (gp : s.getReg .x3 = 0x2200) (stored : HtLayerStored l sig s)
    (ptr : MemWord s 0x24a8 (BitVec.ofNat 64 (htSignatureBase l)))
    (length : MemWord s 0x2498 (BitVec.ofNat 64 (htL l)))
    (limit : MemWord s 0x10058 (BitVec.ofNat 64 (2^htP l))) :
    let t := clearSibling.res.toState s
    Steps Images.signImage s 12 12 t ∧ t.pc = 0x1a38 ∧ HtLayerStored l (clearedSig l sig) t ∧
      Frame s t (fun a => a=htSignatureBase l +16*htL l) := by
  let addr := htSignatureBase l + 16 * htL l
  let t := clearSibling.res.toState s
  have address : s.getMem 0x24a8 + (s.getMem 0x2498 <<< (4:Nat)) = BitVec.ofNat 64 addr := by
    rw [show s.getMem 0x24a8 = _ from ptr, show s.getMem 0x2498 = _ from length, word_shiftNat,word_addNat]
    congr 1; dsimp [addr]; omega
  have rev : (s.getMem 0x2498 <<< (4:Nat)) + s.getMem 0x24a8 = BitVec.ofNat 64 addr :=
    (BitVec.add_comm _ _).trans address
  have physicalAddr : s.getMem 9384#64 + (s.getMem 9368#64 <<< (4:Nat)) = BitVec.ofNat 64 addr := address
  have physicalLimit : s.getMem 65624#64 = BitVec.ofNat 64 (2^htP l) := limit
  have bounds := htSignature_bounds l
  have height : 0 < htH l := by fin_cases l <;> decide
  have inside : addr + 8 < 0xbe0 := by dsimp [addr]; omega
  have valid : accessValid (BitVec.ofNat 64 addr) 8 = true := word_access
    (by change addr+8 ≤ 16777216; omega) (by dsimp [addr]; omega)
  have ob : clearSibling.res.obligs s := by
    simp only [clearSibling.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    simp only [BinOp.eval,show (4#64).toNat%64=4 by decide]
    exact (congrArg (fun a : Word => accessValid a 8) physicalAddr).trans valid
  have mem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 addr then s.getMem (BitVec.ofNat 64 addr) &&& (-BitVec.ofNat 64 (2^htP l))
      else s.getMem a := by
    simp only [t,Result.toState_getMem,clearSibling.res,memEval,Addr.eval,E.eval,BinOp.eval,
      BitVec.add_zero,show (4#64).toNat%64=4 by decide]
    rw [physicalAddr,physicalLimit]
    change (if a=BitVec.ofNat 64 addr then s.getMem (BitVec.ofNat 64 addr) &&&
      ((0:Word)-BitVec.ofNat 64 (2^htP l)) else s.getMem a) = _
    rw [zero_sub]
  have frame : Frame s t (fun a => a=addr) := by
    intro a ha away
    rw [mem,if_neg (word_neNat ha (by omega) away)]
  refine ⟨gpSteps clearSibling pc gp ob,rfl,?_,frame⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have hj := j.isLt
    exact frame.node (by dsimp [addr] at inside; omega) (by dsimp [addr]; omega) (by dsimp [addr]; omega) (stored.wots j)
  · intro j
    by_cases zero : j = R2a.Spec.authZero l
    · subst j
      have n := stored.auth (R2a.Spec.authZero l)
      change MemNode t addr (Function.update sig.auth (R2a.Spec.authZero l)
        (R2a.Spec.carryClear l (sig.auth (R2a.Spec.authZero l))) (R2a.Spec.authZero l))
      rw [Function.update_self]
      have lo : s.getMem (BitVec.ofNat 64 addr) = _ := n.1
      refine ⟨?_,(frame (addr+8) (by omega) (by omega)).trans n.2⟩
      change t.getMem (BitVec.ofNat 64 addr) = _
      rw [mem,if_pos rfl,lo,clearWord]
      rfl
    · have nz : 0 < j.val := by by_contra! h; exact zero (Fin.ext (by change j.val=0; omega))
      change MemNode t _ (Function.update sig.auth (R2a.Spec.authZero l) _ j)
      rw [Function.update_of_ne zero]
      have hj := j.isLt
      exact frame.node (by dsimp [addr] at inside; omega) (by dsimp [addr]; omega) (by dsimp [addr]; omega) (stored.auth j)
  · exact (frame _ (by have := l.isLt; omega) (by have := l.isLt; omega)).trans stored.top
  · exact (frame _ (by have := l.isLt; omega) (by have := l.isLt; omega)).trans stored.counter

end ShrincsGolfCandidate.V3.SignHtRefinement
