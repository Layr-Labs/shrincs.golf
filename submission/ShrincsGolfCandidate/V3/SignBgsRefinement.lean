import ShrincsGolfCandidate.V3.SignBgsLeaves

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode SignFtsRefinement SignBgsLeaves

/-! ### Edge Chain (`0x1718..0x17f0`) -/

shrincs_block bgsEdgeAtCapture := symRunAux {} (signSlice 0x1718 1) 0x1718 1 SymState.init
shrincs_block bgsEdgeSibling := symRunAux {} (signSlice 0x171c 1) 0x171c 1 SymState.init
shrincs_block bgsEdgeOwner := symRunAux {} (signSlice 0x1720 3) 0x1720 3 SymState.init
shrincs_block bgsEdgeStoreNode := symRunAux {noAlias := true} (signSlice 0x172c 10) 0x172c 10 x30Base
shrincs_block bgsEdgeStoreBit := pathRun {} Images.signImage 0x1770 8 0x1754 x30Base
shrincs_block bgsEdgeDone := symRunAux {} (signSlice 0x1770 1) 0x1770 1 SymState.init
shrincs_block bgsEdgeRequest := pathRun {} Images.signImage 0 25 0x1774 hashBases
shrincs_block bgsEdgeReturn := pathRun {} Images.signImage 0x1718 8 0x17d4 hashBases

structure BgsEdgeReady (tree : Word) (ri ow d i step : Nat) (cur : Node129) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  indexReg : s.getReg .x24 = BitVec.ofNat 64 i
  stepReg : s.getReg .x27 = BitVec.ofNat 64 step
  currentLo : s.getReg .x25 = cur.1
  currentHi : s.getReg .x26 = cur.2.1
  currentTop : s.getReg .x13 = topBit64 cur.2.2
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

structure BgsEdgeControl (ri lim count sib capture target sig : Nat) (s : MachineState) : Prop where
  limitReg : s.getReg .x20 = BitVec.ofNat 64 lim
  countReg : s.getReg .x21 = BitVec.ofNat 64 count
  sibling : s.getReg .x22 = BitVec.ofNat 64 sib
  captureReg : s.getReg .x23 = BitVec.ofNat 64 capture
  targetMem : MemWord s 0x2458 (BitVec.ofNat 64 target)
  sigMem : MemWord s 0x2468 (BitVec.ofNat 64 sig)
  maxDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (Spec.bgsDepth ri - 1))

def bgsEdgeDst (sig ri depth : Nat) : Nat := sig + 16 * (Spec.bgsDepth ri - depth)

structure EdgeSaved (s : MachineState) (dst : Nat) (acc : Word) (pos : Nat) (wide : Bool) (cur : Node129) : Prop where
  node : MemNode s dst (node129To128 cur)
  top : MemWord s 0x2408 (writeWideBit acc pos wide cur)
  posMem : MemWord s 0x24c8 (BitVec.ofNat 64 (nextWidePos pos wide))

private def bgsEdgeHeader (ri ow d i st : Word) : Word :=
  12 ||| (ri <<< 8) ||| (ow <<< 12) ||| (d <<< 18) ||| (i <<< 21) ||| (st <<< 28)

private theorem bgsEdgeHeader_eq (ri ow d i st : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hi : i < 64) (hst : st < 16) :
    bgsEdgeHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 d)
      (BitVec.ofNat 64 i) (BitVec.ofNat 64 st) = w0BgsEdge ri ow d i st := by
  have ha : 12 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 < 2 ^ 21 := by omega
  have he : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + i * 2 ^ 21 < 2 ^ 28 := by omega
  have hf : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + i * 2 ^ 21 + st * 2 ^ 28 < 2 ^ 32 := by omega
  change ((((BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 d <<< 18)) ||| (BitVec.ofNat 64 i <<< 21)) ||| (BitVec.ofNat 64 st <<< 28) = _
  rw [word_or_shift 12 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)), word_or_shift _ d 18 hb (hc.trans (by decide)),
    word_or_shift _ i 21 hc (he.trans (by decide)), word_or_shift _ st 28 he (hf.trans (by decide))]
  unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (hd.trans (by decide : 6 < 8)), Nat.mod_eq_of_lt (hi.trans (by decide : 64 < 128)),
    Nat.mod_eq_of_lt hst]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm d, Nat.mul_comm i, Nat.mul_comm st]

private theorem bgsEdgeRequest_words (s : MachineState) (j : Fin 8) :
    MemWord (bgsEdgeRequest.res.toState s) (0x2000 + 8 * j.val)
      (![bgsEdgeHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19) (s.getReg .x24) (s.getReg .x27),
        s.getReg .x8, s.getReg .x25, s.getReg .x26, 0, 0, s.getReg .x13, 0] j) := by
  fin_cases j <;> rfl

/-- Hash one alternating-width BGS edge link and return to `0x1718`. -/
theorem bgsEdgeLink_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d i st : Nat) (cur : Node129) (hp : s.pc = 0x1774)
    (hs : BgsEdgeReady tree ri ow d i st cur s)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hi : i < 64) (hst : st < 16) :
    ∃ t c, Segment h s t c ∧ c.Fits 31 160 1 1 ∧ t.pc = 0x1718 ∧
      BgsEdgeReady tree ri ow d i (st + 1) (stepNode (st + 1) (h (reqBgsEdge ri ow d i st tree cur))) t ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧ Frame s t guardScratch := by
  let pre := bgsEdgeRequest.res.toState s
  let q := reqBgsEdge ri ow d i st tree cur
  let post := writeHash pre (h q)
  let t := bgsEdgeReturn.res.toState post
  have hpre := Segment.ordinary h (hashBasesSteps bgsEdgeRequest hp hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsEdgeRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro j
      have hw := bgsEdgeRequest_words s j
      rw [hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.treeReg, hs.currentLo,
        hs.currentHi, hs.currentTop, bgsEdgeHeader_eq _ _ _ _ _ hr ho hd hi hst] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps bgsEdgeReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hf₁ := Frame.of_constant_writes s bgsEdgeRequest.res guardScratch (by decide +kernel)
  have hf₂ : Frame pre post guardScratch := by
    apply Frame.of_hash
    intro j
    change guardScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * j.val)).toNat
    fin_cases j <;> decide
  have hstep' : s.getReg .x27 + 1 = BitVec.ofNat 64 (st + 1) := by
    rw [hs.stepReg]; exact word_addNat st 1
  have htop' : t.getReg .x13 = topBit64 (stepNode (st + 1) (h q)).2.2 := by
    change ((h q).extractLsb' 128 64 &&& (s.getReg .x27 + 1)) &&& 1#64 = _
    rw [hstep']
    exact altTopWord (h q) (st + 1) (by omega)
  have hlo' : t.getReg .x25 = (stepNode (st + 1) (h q)).1 := by
    unfold stepNode; split_ifs <;> rfl
  have hhi' : t.getReg .x26 = (stepNode (st + 1) (h q)).2.1 := by
    unfold stepNode; split_ifs <;> rfl
  refine ⟨t, _, (hpre.trans he).trans ht, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hstep', hlo', hhi', htop', rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hf₁.trans hf₂⟩

private theorem edgeStoreNode_mem (s : MachineState) (tree : Word) (ri ow d i step sig : Nat) (node : Node129)
    (hs : BgsEdgeReady tree ri ow d i step node s)
    (hptr : MemWord s 0x2468 (BitVec.ofNat 64 sig))
    (hdepth : MemWord s 0x24b8 (BitVec.ofNat 64 (Spec.bgsDepth ri - 1)))
    (hd : d < Spec.bgsDepth ri) (hstepLt : step < 16)
    (ha : sig % 8 = 0) (hb : sig + 16 * (Spec.bgsDepth ri - d) + 16 ≤ 0x1000) :
    let dst := sig + 16 * (Spec.bgsDepth ri - d)
    let t := bgsEdgeStoreNode.res.toState s
    bgsEdgeStoreNode.res.obligs s ∧
      t.pc = (if step % 2 = 1 then 0x1754 else 0x1770) ∧
      t.getReg .x30 = 0x2000 ∧
      MemNode t dst (node129To128 node) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let k := Spec.bgsDepth ri - d
  let dst := sig + 16 * k
  let t := bgsEdgeStoreNode.res.toState s
  have hD : Spec.bgsDepth ri ≤ 6 := by unfold Spec.bgsDepth; split <;> decide
  have hD' : 0 < Spec.bgsDepth ri := by unfold Spec.bgsDepth; split <;> decide
  have hsub : s.getMem 0x24b8#64 + 1#64 - s.getReg .x19 = BitVec.ofNat 64 k := by
    rw [show s.getMem 0x24b8#64 = _ from hdepth, hs.depthReg, word_addNat, Nat.sub_add_cancel hD']
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel hd.le]
  let ptr := s.getMem 0x2468#64 + ((s.getMem 0x24b8#64 + 1#64 - s.getReg .x19) <<< 4)
  have hadd : ptr = BitVec.ofNat 64 dst := by
    unfold ptr
    rw [show s.getMem 0x2468#64 = _ from hptr, hsub, word_shiftNat, word_addNat]
    congr 1; unfold dst; omega
  have hd0 : ptr + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans hadd
  have hd1 : ptr + 8#64 = BitVec.ofNat 64 (dst + 8) := hadd ▸ word_addNat dst 8
  have h0 : dst < 2 ^ 64 := (show dst < 0x1000 by dsimp [dst, k]; omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by dsimp [dst, k]; omega).trans (by decide)
  have hw (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = ptr + 8#64 then s.getReg .x26
      else if a = ptr + 0#64 then s.getReg .x25 else s.getMem a) = _
    rw [hd1, hd0, hs.currentLo, hs.currentHi]
  have hob : bgsEdgeStoreNode.res.obligs s := by
    change accessValid (ptr + 8#64) 8 = true ∧ accessValid (ptr + 0#64) 8 = true
    rw [hd1, hd0]
    have hda : dst % 8 = 0 := by dsimp [dst]; omega
    exact ⟨word_access (by change dst + 8 + 8 ≤ 16777216; dsimp [dst, k]; omega) (by omega),
      word_access (by change dst + 8 ≤ 16777216; dsimp [dst, k]; omega) hda⟩
  have hpc : t.pc = if step % 2 = 1 then 0x1754 else 0x1770 := by
    change (if (s.getReg .x27 &&& 1#64) == 0#64 then (0x1770 : Word) else 0x1754) = _
    rw [hs.stepReg]
    have hm : BitVec.ofNat 64 step &&& 1#64 = BitVec.ofNat 64 (step % 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hstepLt.trans (by decide : 16 < 2 ^ 64)),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod,
        Nat.mod_eq_of_lt ((Nat.mod_lt step (by decide)).trans (by decide : 2 < 2 ^ 64))]
    rw [hm]
    by_cases ho : step % 2 = 1
    · rw [ho]; rfl
    · have he : step % 2 = 0 := by omega
      rw [he]; rfl
  refine ⟨hob, hpc, rfl, ⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    rw [hw, if_neg (word_neNat h0 h1 (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1
    rw [hw, if_pos rfl]
  · intro j hj hnot
    rw [hw, if_neg (word_neNat hj h1 (fun e => hnot (Or.inr e))),
      if_neg (word_neNat hj h0 (fun e => hnot (Or.inl e)))]

private theorem edgeStoreBit_mem (s : MachineState) (pos : Nat) (cur : Node129)
    (hpos : MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (htop : s.getReg .x13 = topBit64 cur.2.2) :
    let t := bgsEdgeStoreBit.res.toState s
    MemWord t 0x2408 (writeWideBit (s.getMem 0x2408) pos true cur) ∧
      MemWord t 0x24c8 (BitVec.ofNat 64 (pos + 1)) ∧
      Frame s t (fun a => a = 0x2408 ∨ a = 0x24c8) := by
  have hsh : (s.getMem 0x24c8).toNat % 64 = pos := by
    rw [show s.getMem 0x24c8 = _ from hpos, word_toNat_of_lt _ (hposLt.trans (by decide)),
      Nat.mod_eq_of_lt hposLt]
  refine ⟨?_, ?_, Frame.of_constant_writes s bgsEdgeStoreBit.res _ (by decide +kernel)⟩
  · change s.getMem 0x2408 ||| (s.getReg .x13 <<< ((s.getMem 0x24c8).toNat % 64)) = _
    rw [htop, hsh]; rfl
  · change s.getMem 0x24c8 + 1 = _
    rw [show s.getMem 0x24c8 = _ from hpos]
    exact word_addNat pos 1

private theorem branch_neNat (a b : Word) (i j : Nat) (x y : Word)
    (ha : a = BitVec.ofNat 64 i) (hb : b = BitVec.ofNat 64 j)
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (if a != b then x else y) = if i = j then y else x := by
  rw [ha, hb]
  by_cases he : i = j
  · simp [he]
  · simp [he, word_neNat hi hj he]

private def edgeSelected (ow i step target sib capture : Nat) : Prop :=
  step = capture ∧ i = sib ∧ ow = target

private def edgeCaptureWrites (ow i step target sib capture dst a : Nat) : Prop :=
  edgeSelected ow i step target sib capture ∧ guardWrites dst a

theorem bgsEdgeCapture_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow d i step : Nat)
    (lim count sib capture target sig pos : Nat) (node : Node129)
    (hp : s.pc = 0x1718) (hs : BgsEdgeReady tree ri ow d i step node s)
    (hc : BgsEdgeControl ri lim count sib capture target sig s)
    (hpos : edgeSelected ow i step target sib capture → MemWord s 0x24c8 (BitVec.ofNat 64 pos))
    (hposLt : pos < 64)
    (hlim : lim ≤ 10) (hstep : step ≤ lim) (hcap : capture ≤ lim)
    (hi : i < 64) (hsib : sib < 64) (ho : ow < 64) (htarget : target < 64)
    (hd : d < Spec.bgsDepth ri) (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits 23 23 0 0 ∧
      t.pc = (if step < lim then 0x1774 else 0x17f0) ∧
      BgsEdgeReady tree ri ow d i step node t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
      (edgeSelected ow i step target sib capture → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) pos wide node) ∧
      Frame s t (edgeCaptureWrites ow i step target sib capture (bgsEdgeDst sig ri d)) := by
  let wide := decide (capture % 2 = 1)
  let dst := bgsEdgeDst sig ri d
  have post (u : MachineState) (c : Cost) (hseg : Segment h s u c) (hcost : c.Fits 22 22 0 0)
      (hpu : u.pc = 0x1770) (hru : BgsEdgeReady tree ri ow d i step node u)
      (hcu : BgsEdgeControl ri lim count sib capture target sig u)
      (hm : edgeSelected ow i step target sib capture → EdgeSaved u dst (s.getMem 0x2408) pos wide node)
      (hf : Frame s u (edgeCaptureWrites ow i step target sib capture dst)) :
      ∃ t c, Segment h s t c ∧ c.Fits 23 23 0 0 ∧
        t.pc = (if step < lim then 0x1774 else 0x17f0) ∧
        BgsEdgeReady tree ri ow d i step node t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
        (edgeSelected ow i step target sib capture → EdgeSaved t dst (s.getMem 0x2408) pos wide node) ∧
        Frame s t (edgeCaptureWrites ow i step target sib capture dst) := by
    let t := bgsEdgeDone.res.toState u
    have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsEdgeDone (s := u)
      (signSlice_code (by decide) (by decide) (by decide)) (hpu ▸ SymState.init_toState u) trivial)
    have hpc : t.pc = if step < lim then 0x1774 else 0x17f0 := by
      change (if !BitVec.ult (u.getReg .x27) (u.getReg .x20) then (0x17f0 : Word) else 0x1774) = _
      have hl' : lim < 2 ^ 64 := hlim.trans_lt (by decide)
      rw [hru.stepReg, hcu.limitReg]
      simp only [BitVec.ult, word_toNat_of_lt _ (hstep.trans_lt hl'), word_toNat_of_lt _ hl']
      split <;> simp_all
    refine ⟨t, _, hseg.trans ht, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide), hpc,
      ⟨hru.treeReg, hru.roundReg, hru.ownerReg, hru.depthReg, hru.indexReg, hru.stepReg,
        hru.currentLo, hru.currentHi, hru.currentTop, hru.inputBase, hru.outputBase⟩,
      ⟨hcu.limitReg, hcu.countReg, hcu.sibling, hcu.captureReg, hcu.targetMem, hcu.sigMem, hcu.maxDepth⟩,
      fun hsel => ⟨(hm hsel).node, (hm hsel).top, (hm hsel).posMem⟩, hf⟩
  let a := bgsEdgeAtCapture.res.toState s
  have haSeg : Segment h s a ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsEdgeAtCapture (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpa : a.pc = if step = capture then 0x171c else 0x1770 :=
    branch_neNat _ _ _ _ _ _ hs.stepReg hc.captureReg (hstep.trans_lt (hlim.trans_lt (by decide)))
      (hcap.trans_lt (hlim.trans_lt (by decide)))
  by_cases hst : step = capture
  · let b := bgsEdgeSibling.res.toState a
    have hbSeg : Segment h a b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsEdgeSibling (s := a)
      (signSlice_code (by decide) (by decide) (by decide)) ((hpa.trans (if_pos hst)) ▸ SymState.init_toState a) trivial)
    have hpb : b.pc = if i = sib then 0x1720 else 0x1770 :=
      branch_neNat _ _ _ _ _ _ hs.indexReg hc.sibling (hi.trans (by decide)) (hsib.trans (by decide))
    by_cases hsi : i = sib
    · let u := bgsEdgeOwner.res.toState b
      have huSeg : Segment h b u ⟨3, 3, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsEdgeOwner (s := b)
        (signSlice_code (by decide) (by decide) (by decide)) ((hpb.trans (if_pos hsi)) ▸ SymState.init_toState b) trivial)
      have hpu : u.pc = if ow = target then 0x172c else 0x1770 :=
        branch_neNat _ _ _ _ _ _ hs.ownerReg hc.targetMem (ho.trans (by decide)) (htarget.trans (by decide))
      by_cases how : ow = target
      · have hsel : edgeSelected ow i step target sib capture := ⟨hst, hsi, how⟩
        have hu30 : u.getReg .x30 = 0x2000 := rfl
        have huReady : BgsEdgeReady tree ri ow d i step node u :=
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
            hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        let t1 := bgsEdgeStoreNode.res.toState u
        obtain ⟨hob1, hpc1, ht1_30, hnode1, hf1⟩ := edgeStoreNode_mem u tree ri ow d i step sig node
          huReady hc.sigMem hc.maxDepth hd (by omega) ha hb
        have ht1Seg : Segment h u t1 ⟨10, 10, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsEdgeStoreNode (s := u)
          (signSlice_code (by decide) (by decide) (by decide))
          (x30Base_toState u 0x172c (hpu.trans (if_pos how)) hu30) hob1)
        have hdstB : sig + 16 * (Spec.bgsDepth ri - d) + 16 ≤ 0x1000 := hb
        have hposU : MemWord u 0x24c8 (BitVec.ofNat 64 pos) := hpos hsel
        have hposT1 : MemWord t1 0x24c8 (BitVec.ofNat 64 pos) :=
          (hf1 0x24c8 (by decide) (by omega)).trans hposU
        have haccT1 : t1.getMem 0x2408 = s.getMem 0x2408 :=
          hf1 0x2408 (by decide) (by omega)
        have hctlT1 : BgsEdgeControl ri lim count sib capture target sig t1 :=
          ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg,
            (hf1 0x2458 (by decide) (by omega)).trans hc.targetMem,
            (hf1 0x2468 (by decide) (by omega)).trans hc.sigMem,
            (hf1 0x24b8 (by decide) (by omega)).trans hc.maxDepth⟩
        by_cases hodd : step % 2 = 1
        · have hwide : wide = true := by dsimp [wide]; rw [← hst]; simp [hodd]
          let t2 := bgsEdgeStoreBit.res.toState t1
          have ht2Seg : Segment h t1 t2 ⟨7, 7, 0, 0⟩ := by
            have hr := (pathRun_sound {} Images.signImage 0x1770 t1 _ _ _ _ bgsEdgeStoreBit
              ((Oblig.all_iff t1 _).mp trivial)).1
            rw [x30Base_toState t1 0x1754 (hpc1.trans (if_pos hodd)) ht1_30] at hr
            exact Segment.ordinary h hr
          obtain ⟨htop2, hpos2, hf2⟩ := edgeStoreBit_mem t1 pos node hposT1 hposLt hs.currentTop
          rw [haccT1] at htop2
          have hnode2 : MemNode t2 dst (node129To128 node) :=
            hf2.node ((show dst + 8 < 0x1000 by unfold dst; omega).trans (by decide))
              (by unfold dst; omega) (by unfold dst; omega) hnode1
          have hctlT2 : BgsEdgeControl ri lim count sib capture target sig t2 :=
            ⟨hctlT1.limitReg, hctlT1.countReg, hctlT1.sibling, hctlT1.captureReg,
              (hf2 0x2458 (by decide) (by decide)).trans hctlT1.targetMem,
              (hf2 0x2468 (by decide) (by decide)).trans hctlT1.sigMem,
              (hf2 0x24b8 (by decide) (by decide)).trans hctlT1.maxDepth⟩
          refine post t2 _ ((((haSeg.trans hbSeg).trans huSeg).trans ht1Seg).trans ht2Seg) (by decide) rfl
            ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
              hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩ hctlT2
            (fun _ => by rw [hwide]; exact ⟨hnode2, htop2, hpos2⟩)
            ((hf1.weaken (fun a ha' => ⟨hsel, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩)).trans
              (hf2.weaken (fun a ha' => ⟨hsel, Or.inr (Or.inr ha')⟩)))
        · have hwide : wide = false := by dsimp [wide]; rw [← hst]; simp [hodd]
          refine post t1 _ (((haSeg.trans hbSeg).trans huSeg).trans ht1Seg) (by decide) (hpc1.trans (if_neg hodd))
            ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
              hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩ hctlT1
            (fun _ => by rw [hwide]; exact ⟨hnode1, haccT1, hposT1⟩)
            (hf1.weaken (fun a ha' => ⟨hsel, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩))
      · exact post u _ ((haSeg.trans hbSeg).trans huSeg) (by decide) (hpu.trans (if_neg how))
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
            hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
          ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
          (fun hsel => False.elim (how hsel.2.2)) (Frame.refl _ _)
    · exact post b _ (haSeg.trans hbSeg) (by decide) (hpb.trans (if_neg hsi))
        ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
          hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
        (fun hsel => False.elim (hsi hsel.2.1)) (Frame.refl _ _)
  · exact post a _ haSeg (by decide) (hpa.trans (if_neg hst))
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg,
        hs.currentLo, hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
      (fun hsel => False.elim (hst hsel.1)) (Frame.refl _ _)

theorem bgsEdgeLoop (h : Hash) (s : MachineState) (tree : Word) (ri ow d i lim count sib capture target sig pos : Nat)
    (start : Node129) (hp : s.pc = 0x1718)
    (hs : BgsEdgeReady tree ri ow d i 0 start s)
    (hc : BgsEdgeControl ri lim count sib capture target sig s)
    (hpos : ow = target → i = sib → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8) (hi : i < 64) (hsib : sib < 64)
    (ho : ow < 64) (htarget : target < 64) (hd : d < Spec.bgsDepth ri)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let node := Spec.bgsEdgeChainF h ri ow d i tree start 0
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (54 * lim + 23) (183 * lim + 23) lim lim ∧ t.pc = 0x17f0 ∧
      BgsEdgeReady tree ri ow d i lim (node lim) t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
      (ow = target → i = sib → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) pos wide (node capture)) ∧
      Frame s t (fun a => guardScratch a ∨ (ow = target ∧ i = sib ∧ guardWrites (bgsEdgeDst sig ri d) a)) := by
  let node := Spec.bgsEdgeChainF h ri ow d i tree start 0
  let wide := decide (capture % 2 = 1)
  let dst := bgsEdgeDst sig ri d
  let writes := fun a => guardScratch a ∨ (ow = target ∧ i = sib ∧ guardWrites dst a)
  let inv := fun j t =>
    t.pc = 0x1718 ∧ BgsEdgeReady tree ri ow d i j (node j) t ∧
    BgsEdgeControl ri lim count sib capture target sig t ∧
    (ow = target → i = sib → capture < j → EdgeSaved t dst (s.getMem 0x2408) pos wide (node capture)) ∧
    (j ≤ capture → MemWord t 0x2408 (s.getMem 0x2408) ∧ (ow = target → i = sib → MemWord t 0x24c8 (BitVec.ofNat 64 pos))) ∧
    Frame s t writes
  have hdepth : Spec.bgsDepth ri ≤ 6 := by unfold Spec.bgsDepth; split <;> decide
  have hdst : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by unfold dst; omega).trans (by decide)
  have widen {t u : MachineState} {j : Nat} (hf : Frame t u (edgeCaptureWrites ow i j target sib capture dst)) :
      Frame t u writes := hf.weaken (fun _ hw => Or.inr ⟨hw.1.2.2, hw.1.2.1, hw.2⟩)
  have carry (j : Nat) (t u : MachineState) (ht : inv j t)
      (hm : edgeSelected ow i j target sib capture → EdgeSaved u dst (t.getMem 0x2408) pos wide (node j))
      (hf : Frame t u (edgeCaptureWrites ow i j target sib capture dst))
      (how : ow = target) (hidx : i = sib) (hbefore : capture ≤ j) :
      EdgeSaved u dst (s.getMem 0x2408) pos wide (node capture) := by
    by_cases he : j = capture
    · have hnode := hm ⟨he, hidx, how⟩
      have hmask : t.getMem 0x2408 = s.getMem 0x2408 := (ht.2.2.2.2.1 (by omega)).1
      rwa [he, hmask] at hnode
    · have hnode := ht.2.2.2.1 how hidx (by omega)
      exact ⟨hf.node hdst (fun hw => he hw.1.1) (fun hw => he hw.1.1) hnode.node,
        (hf 0x2408 (by decide) (fun hw => he hw.1.1)).trans hnode.top,
        (hf 0x24c8 (by decide) (fun hw => he hw.1.1)).trans hnode.posMem⟩
  have advance (j : Nat) (t : MachineState) (hj : j < lim) (ht : inv j t) :
      ∃ u c, Segment h t u c ∧ c.Fits 54 183 1 1 ∧ inv (j + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hmem, hframe⟩ :=
      bgsEdgeCapture_steps h t tree ri ow d i j lim count sib capture target sig pos (node j)
        ht.1 ht.2.1 ht.2.2.1 (fun hsel => (ht.2.2.2.2.1 (by have := hsel.1; omega)).2 hsel.2.2 hsel.2.1)
        hposLt hlim hj.le hcap hi hsib ho htarget hd ha hb
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hf0, hf1, hf2, hf3, hfv⟩ :=
      bgsEdgeLink_steps h u tree ri ow d i j (node j) (hpc.trans (if_pos hj)) hready hr ho
        (hd.trans_le hdepth) hi (by omega)
    have hnode : stepNode (j + 1) (h (reqBgsEdge ri ow d i j tree (node j))) = node (j + 1) := by
      calc
        _ = Spec.bgsEdgeChainF h ri ow d i tree (node j) j 1 := rfl
        _ = node (j + 1) := by
          simpa only [Nat.zero_add] using Spec.bgsEdgeChainF_add h ri ow d i tree start 0 j 1
    have hrv' : BgsEdgeReady tree ri ow d i (j + 1) (node (j + 1)) v := hnode ▸ hrv
    have hctl : BgsEdgeControl ri lim count sib capture target sig v :=
      ⟨hf0.trans hcontrol.limitReg, hf1.trans hcontrol.countReg, hf2.trans hcontrol.sibling,
        hf3.trans hcontrol.captureReg, (hfv _ (by decide) (by decide)).trans hcontrol.targetMem,
        (hfv _ (by decide) (by decide)).trans hcontrol.sigMem,
        (hfv _ (by decide) (by decide)).trans hcontrol.maxDepth⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl, ?_, ?_, ?_⟩
    · intro how hidx hbefore
      have hs := carry j t u ht hmem hframe how hidx (by omega)
      exact ⟨hfv.node hdst (by unfold guardScratch; omega) (by unfold guardScratch; omega) hs.node,
        (hfv 0x2408 (by decide) (by decide)).trans hs.top,
        (hfv 0x24c8 (by decide) (by decide)).trans hs.posMem⟩
    · intro hbefore
      refine ⟨(hfv 0x2408 (by decide) (by decide)).trans
        ((hframe 0x2408 (by decide) (fun hw => by have := hw.1.1; omega)).trans (ht.2.2.2.2.1 (by omega)).1),
        fun how hidx => (hfv 0x24c8 (by decide) (by decide)).trans
        ((hframe 0x24c8 (by decide) (fun hw => by have := hw.1.1; omega)).trans ((ht.2.2.2.2.1 (by omega)).2 how hidx))⟩
    · exact (ht.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))
  obtain ⟨t, c, ht, hcost, hinv⟩ := countedLoop h inv 54 183 1 1 advance s
    ⟨hp, hs, hc, fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => ⟨rfl, hpos⟩, Frame.refl _ _⟩
  obtain ⟨u, ca, hu, hca, hpu, hready, hctl, hmem, hf⟩ :=
    bgsEdgeCapture_steps h t tree ri ow d i lim lim count sib capture target sig pos (node lim)
      hinv.1 hinv.2.1 hinv.2.2.1 (fun hsel => (hinv.2.2.2.2.1 (by have := hsel.1; omega)).2 hsel.2.2 hsel.2.1)
      hposLt hlim le_rfl hcap hi hsib ho htarget hd ha hb
  refine ⟨u, _, ht.trans hu, ?_, hpu.trans (if_neg (Nat.lt_irrefl _)), hready, hctl, ?_, hinv.2.2.2.2.2.trans (widen hf)⟩
  · simpa only [Nat.one_mul, Nat.add_zero] using hcost.add hca
  · intro how hidx
    exact carry lim t u hinv hmem hf how hidx hcap

/-! ### Selective-Wide BGS Merge (`0x1818..0x18d4`) -/

shrincs_block bgsMergeBranch := symRunAux {} (signSlice 0x1818 1) 0x1818 1 SymState.init
shrincs_block bgsMergeRequest := pathRun {noAlias := true} Images.signImage 0 32 0x181c hashBases
shrincs_block bgsMergeRead := symRunAux {} (signSlice 0x1898 4) 0x1898 4 hashBases
shrincs_block bgsMergeCheckD := symRunAux {} (signSlice 0x18a8 1) 0x18a8 1 SymState.init
shrincs_block bgsMergeReadTop := pathRun {} Images.signImage 0x18b4 3 0x18ac hashBases
shrincs_block bgsMergeStore := pathRun {} Images.signImage 0x1818 9 0x18b4 SymState.init

structure BgsMergeReady (tree : Word) (ri ow d p count : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  parent : s.getReg .x24 = BitVec.ofNat 64 p
  countReg : s.getReg .x21 = BitVec.ofNat 64 count
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def bgsMergeHeader (ri ow d p : Word) : Word :=
  16 ||| (ri <<< 8) ||| (ow <<< 12) ||| (d <<< 18) ||| (p <<< 21)

private theorem bgsMergeHeader_eq (ri ow d p : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hp : p < 32) :
    bgsMergeHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 d)
      (BitVec.ofNat 64 p) = w0BgsMerge ri ow d p := by
  have ha : 16 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 < 2 ^ 21 := by omega
  have he : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + p * 2 ^ 21 < 2 ^ 28 := by omega
  change (((BitVec.ofNat 64 16 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 d <<< 18)) ||| (BitVec.ofNat 64 p <<< 21) = _
  rw [word_or_shift 16 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)), word_or_shift _ d 18 hb (hc.trans (by decide)),
    word_or_shift _ p 21 hc (he.trans (by decide))]
  unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (hd.trans (by decide : 6 < 8)), Nat.mod_eq_of_lt (hp.trans (by decide : 32 < 64))]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm d, Nat.mul_comm p]

private theorem bgsMergeAddress (s : MachineState) (p shift off : Nat)
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) :
    (s.getReg .x24 <<< shift) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (0x4000 + p * 2 ^ shift + off) := by
  rw [hp, word_shiftNat, word_addNat]
  congr 1; omega

private theorem bgsMergeBranch_pc (s : MachineState) (p count : Nat)
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) (hc : s.getReg .x21 = BitVec.ofNat 64 count)
    (hsmall : p ≤ count) (hcount : count ≤ 32) :
    (bgsMergeBranch.res.toState s).pc = if p < count then 0x181c else 0x18d4 := by
  change (if !BitVec.ult (s.getReg .x24) (s.getReg .x21) then (0x18d4 : Word) else 0x181c) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsMergeRequest_obligs {s : MachineState} {p : Nat}
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) (hsmall : p < 32) :
    bgsMergeRequest.res.obligs s := by
  have valid (o : Nat) (ho : o ≤ 48) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o)) 8 = true := by
    rw [bgsMergeAddress s p 6 o hp]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  have separate (o low : Nat) (ho : o ≤ 48) (hlow : low < 0x4000) :
      ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [bgsMergeAddress s p 6 o hp]
    have hb : 0x4000 + p * 2 ^ 6 + o < 0x4800 := by omega
    exact word_neNat (hb.trans (by decide)) (hlow.trans (by decide)) (by omega)
  simp only [bgsMergeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact separate 48 0x2000 (by decide) (by decide)
  · exact separate 48 0x2008 (by decide) (by decide)
  · exact separate 48 0x2010 (by decide) (by decide)
  · exact separate 48 0x2018 (by decide) (by decide)
  · exact separate 48 0x2020 (by decide) (by decide)
  · exact separate 48 0x2028 (by decide) (by decide)
  · exact separate 48 0x2030 (by decide) (by decide)
  · exact valid 48 (by decide) (by decide)
  · exact separate 16 0x2000 (by decide) (by decide)
  · exact separate 16 0x2008 (by decide) (by decide)
  · exact separate 16 0x2010 (by decide) (by decide)
  · exact separate 16 0x2018 (by decide) (by decide)
  · exact separate 16 0x2020 (by decide) (by decide)
  · exact separate 16 0x2028 (by decide) (by decide)
  · exact valid 16 (by decide) (by decide)
  · exact separate 40 0x2000 (by decide) (by decide)
  · exact separate 40 0x2008 (by decide) (by decide)
  · exact separate 40 0x2010 (by decide) (by decide)
  · exact separate 40 0x2018 (by decide) (by decide)
  · exact separate 40 0x2020 (by decide) (by decide)
  · exact valid 40 (by decide) (by decide)
  · exact separate 32 0x2000 (by decide) (by decide)
  · exact separate 32 0x2008 (by decide) (by decide)
  · exact separate 32 0x2010 (by decide) (by decide)
  · exact separate 32 0x2018 (by decide) (by decide)
  · exact valid 32 (by decide) (by decide)
  · exact separate 8 0x2000 (by decide) (by decide)
  · exact separate 8 0x2008 (by decide) (by decide)
  · exact separate 8 0x2010 (by decide) (by decide)
  · exact valid 8 (by decide) (by decide)
  · exact separate 0 0x2000 (by decide) (by decide)
  · exact separate 0 0x2008 (by decide) (by decide)
  · exact valid 0 (by decide) (by decide)

private theorem bgsMergeRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsMergeRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x24 <<< 6
      ![bgsMergeHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19) (s.getReg .x24), s.getReg .x8,
        s.getMem (a + 0x4000), s.getMem (a + 0x4008), s.getMem (a + 0x4020),
        s.getMem (a + 0x4028), s.getMem (a + 0x4010), s.getMem (a + 0x4030)] i) := by
  fin_cases i <;> rfl

private theorem bgsMergeRequest_hash (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d p count : Nat) (left right : Node129)
    (hs : BgsMergeReady tree ri ow d p count s)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hp : p < 32)
    (hm₀ : MemNode129 s (0x4000 + 32 * (2 * p)) left)
    (hm₁ : MemNode129 s (0x4000 + 32 * (2 * p + 1)) right) :
    let pre := bgsMergeRequest.res.toState s
    let query := reqBgsMerge ri ow d p tree left right
    Segment h pre (writeHash pre (h query)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall bgsMergeRequest s (bgsMergeRequest_obligs hs.parent hp) rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hu := bgsMergeRequest_words s i
    have hword (o : Nat) : (s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o) =
        BitVec.ofNat 64 (0x4000 + 64 * p + o) := by
      simpa only [Nat.reducePow, Nat.mul_comm 64 p] using bgsMergeAddress s p 6 o hs.parent
    have he0 : s.getMem ((s.getReg .x24 <<< 6) + 0x4000) = left.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 0)) = _
      rw [hword 0, show 0x4000 + 64 * p + 0 = 0x4000 + 32 * (2 * p) by omega]; exact hm₀.1
    have he1 : s.getMem ((s.getReg .x24 <<< 6) + 0x4008) = left.2.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) = _
      rw [hword 8, show 0x4000 + 64 * p + 8 = 0x4000 + 32 * (2 * p) + 8 by omega]; exact hm₀.2.1
    have he2 : s.getMem ((s.getReg .x24 <<< 6) + 0x4020) = right.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) = _
      rw [hword 32, show 0x4000 + 64 * p + 32 = 0x4000 + 32 * (2 * p + 1) by omega]; exact hm₁.1
    have he3 : s.getMem ((s.getReg .x24 <<< 6) + 0x4028) = right.2.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) = _
      rw [hword 40, show 0x4000 + 64 * p + 40 = 0x4000 + 32 * (2 * p + 1) + 8 by omega]; exact hm₁.2.1
    have he4 : s.getMem ((s.getReg .x24 <<< 6) + 0x4010) = topBit64 left.2.2 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) = _
      rw [hword 16, show 0x4000 + 64 * p + 16 = 0x4000 + 32 * (2 * p) + 16 by omega]; exact hm₀.2.2
    have he5 : s.getMem ((s.getReg .x24 <<< 6) + 0x4030) = topBit64 right.2.2 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) = _
      rw [hword 48, show 0x4000 + 64 * p + 48 = 0x4000 + 32 * (2 * p + 1) + 16 by omega]; exact hm₁.2.2
    dsimp only at hu
    rw [he0, he1, he2, he3, he4, he5, hs.roundReg, hs.ownerReg, hs.depthReg, hs.parent, hs.treeReg,
      bgsMergeHeader_eq _ _ _ _ hr ho hd hp] at hu
    exact hu

private theorem bgsMergeStore_frame (s : MachineState) (p : Nat) (node : Node129)
    (hi : s.getReg .x24 = BitVec.ofNat 64 p) (hlt : p < 32)
    (hlo : s.getReg .x7 = node.1) (hhi : s.getReg .x28 = node.2.1) (htop : s.getReg .x13 = topBit64 node.2.2) :
    let dst := 0x4000 + 32 * p
    let t := bgsMergeStore.res.toState s
    bgsMergeStore.res.obligs s ∧ MemNode129 t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * p
  have ha (off : Nat) :
      (s.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) = BitVec.ofNat 64 (dst + off) := by
    simpa only [dst, Nat.reducePow, Nat.mul_comm p 32] using bgsMergeAddress s p 5 off hi
  have ha0 := ha 0; simp only [Nat.add_zero] at ha0
  change (s.getReg .x24 <<< 5) + 0x4000#64 = BitVec.ofNat 64 dst at ha0
  have ha8 : (s.getReg .x24 <<< 5) + 0x4008#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have ha16 : (s.getReg .x24 <<< 5) + 0x4010#64 = BitVec.ofNat 64 (dst + 16) := ha 16
  have hbound : dst + 16 < 0x4800 := by dsimp [dst]; omega
  have hb (off : Nat) (hoff : off ≤ 16) (halign : off % 8 = 0) :
      accessValid (BitVec.ofNat 64 (dst + off)) 8 = true :=
    word_access (by change dst + off + 8 ≤ 16777216; omega) (by dsimp [dst]; omega)
  have hob : bgsMergeStore.res.obligs s := by
    change accessValid ((s.getReg .x24 <<< 5) + 0x4010#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4008#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4000#64) 8 = true
    rw [ha16, ha8, ha0]
    exact ⟨hb 16 (by decide) (by decide), hb 8 (by decide) (by decide), hb 0 (by decide) (by decide)⟩
  have hw (a : Word) : (bgsMergeStore.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 16) then topBit64 node.2.2
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = (s.getReg .x24 <<< 5) + 0x4010#64 then s.getReg .x13
      else if a = (s.getReg .x24 <<< 5) + 0x4008#64 then s.getReg .x28
      else if a = (s.getReg .x24 <<< 5) + 0x4000#64 then s.getReg .x7 else s.getMem a) = _
    rw [ha16, ha8, ha0, hlo, hhi, htop]
  exact ⟨hob, nodeStore129 (hbound.trans (by decide)) hw⟩

def bgsMergeOut (ri d : Nat) (ans : BitVec 256) : Node129 :=
  if ri ≠ 0 ∧ d = 0 then loNode129 ans else node128To129 (loNode ans)

theorem bgsMergeStep (h : Hash) (tree : Word) (ri ow d p count : Nat) (s : MachineState)
    (hs : BgsMergeReady tree ri ow d p count s) (hentry : s.pc = 0x1818) (hr : ri < 8) (ho : ow < 64) (hd : d < 6)
    (hp : p < count) (hc : count ≤ 32) (left right : Node129)
    (hleft : MemNode129 s (0x4000 + 32 * (2 * p)) left)
    (hright : MemNode129 s (0x4000 + 32 * (2 * p + 1)) right) :
    let node := bgsMergeOut ri d (h (reqBgsMerge ri ow d p tree left right))
    ∃ t c, Segment h s t c ∧ c.Fits 47 176 1 1 ∧ t.pc = 0x1818 ∧ BgsMergeReady tree ri ow d (p + 1) count t ∧
      MemNode129 t (0x4000 + 32 * p) node ∧
      Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * p ∨
        a = 0x4000 + 32 * p + 8 ∨ a = 0x4000 + 32 * p + 16) := by
  let b := bgsMergeBranch.res.toState s
  have hb : b.pc = 0x181c := (bgsMergeBranch_pc s p count hs.parent hs.countReg hp.le hc).trans (if_pos hp)
  have h₁ := Segment.ordinary h (signBlockSteps bgsMergeBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hentry ▸ SymState.init_toState s) trivial)
  have hsmall := hp.trans_le hc
  have hreg : BgsMergeReady tree ri ow d p count b :=
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.parent, hs.countReg, hs.inputBase, hs.outputBase⟩
  have h₂ := Segment.ordinary h (hashBasesSteps bgsMergeRequest hb hs.inputBase hs.outputBase
    (bgsMergeRequest_obligs hs.parent hsmall))
  have h₃ := bgsMergeRequest_hash h b tree ri ow d p count left right hreg hr ho hd hsmall
    ⟨hleft.1, hleft.2.1, hleft.2.2⟩ ⟨hright.1, hright.2.1, hright.2.2⟩
  let pre := bgsMergeRequest.res.toState b
  let ans := h (reqBgsMerge ri ow d p tree left right)
  let post := writeHash pre ans
  let node := bgsMergeOut ri d ans
  have hpre : Frame s pre guardScratch := Frame.of_constant_writes b bgsMergeRequest.res guardScratch (by decide +kernel)
  have hpost : Frame pre post guardScratch := (hashOutputFrame pre ans rfl).weaken (fun _ hw => Or.inr hw)
  -- Selective-wide read (`0x1898..0x18b4`)
  let r1 := bgsMergeRead.res.toState post
  have hr1 : Segment h post r1 ⟨4, 4, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsMergeRead (s := post)
    (signSlice_code (by decide) (by decide) (by decide)) ((hashBases_toState post 0x1898 rfl rfl).trans (setPC_self post)) trivial)
  have hr1Pc : r1.pc = if ri = 0 then 0x18b4 else 0x18a8 := by
    change (if s.getReg .x9 == 0#64 then (0x18b4 : Word) else 0x18a8) = _
    rw [hs.roundReg]
    by_cases hri0 : ri = 0
    · subst ri; rfl
    · simp [hri0, word_neNat (hr.trans (by decide)) (by decide) hri0]
  have hloNode : (loNode ans).1 = node.1 ∧ (loNode ans).2 = node.2.1 := by
    unfold node bgsMergeOut; split_ifs <;> exact ⟨rfl, rfl⟩
  have finish (u : MachineState) (cu : Cost) (hseg : Segment h post u cu) (hcu : cu.Fits 7 7 0 0)
      (hpu : u.pc = 0x18b4) (hm : u.mem = post.mem)
      (h8 : u.getReg .x8 = tree) (h9 : u.getReg .x9 = BitVec.ofNat 64 ri)
      (h18 : u.getReg .x18 = BitVec.ofNat 64 ow) (h19 : u.getReg .x19 = BitVec.ofNat 64 d)
      (h24 : u.getReg .x24 = BitVec.ofNat 64 p) (h21 : u.getReg .x21 = BitVec.ofNat 64 count)
      (h31 : u.getReg .x31 = 0x2000) (h3 : u.getReg .x3 = 0x2200)
      (h7 : u.getReg .x7 = node.1) (h28 : u.getReg .x28 = node.2.1) (h13 : u.getReg .x13 = topBit64 node.2.2) :
      ∃ t c, Segment h s t c ∧ c.Fits 47 176 1 1 ∧ t.pc = 0x1818 ∧ BgsMergeReady tree ri ow d (p + 1) count t ∧
        MemNode129 t (0x4000 + 32 * p) node ∧
        Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * p ∨
          a = 0x4000 + 32 * p + 8 ∨ a = 0x4000 + 32 * p + 16) := by
    let t := bgsMergeStore.res.toState u
    obtain ⟨hob, hnode, hframe⟩ := bgsMergeStore_frame u p node h24 hsmall h7 h28 h13
    have hst := Segment.ordinary h (blockSteps bgsMergeStore hpu hob)
    have hpu_frame : Frame post u guardScratch := fun a _ _ => congrFun hm (BitVec.ofNat 64 a)
    have hn : t.getReg .x24 = BitVec.ofNat 64 (p + 1) := by
      change u.getReg .x24 + 1 = _; rw [h24]; exact word_addNat p 1
    refine ⟨t, _, ((((h₁.trans h₂).trans h₃).trans hseg).trans hst), ?_, rfl,
      ⟨h8, h9, h18, h19, hn, h21, h31, h3⟩, hnode,
      (((hpre.trans hpost).trans hpu_frame).weaken (fun _ hw => Or.inl hw)).trans (hframe.weaken (fun _ hw => Or.inr hw))⟩
    have hc1 : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hc2 : (⟨30, 30, 0, 0⟩ : Cost).Fits 30 30 0 0 := by decide
    have hc3 : (⟨1, 130, 1, 1⟩ : Cost).Fits 1 130 1 1 := by decide
    have hc4 : (⟨8, 8, 0, 0⟩ : Cost).Fits 8 8 0 0 := by decide
    exact (((hc1.add hc2).add hc3).add hcu).add hc4
  by_cases hri0 : ri = 0
  · have htop0 : r1.getReg .x13 = topBit64 node.2.2 := by
      unfold node bgsMergeOut; rw [if_neg (fun h' => h'.1 hri0)]; rfl
    exact finish r1 _ hr1 (by decide) (hr1Pc.trans (if_pos hri0)) rfl
      hs.treeReg hs.roundReg hs.ownerReg hs.depthReg hs.parent hs.countReg rfl rfl
      hloNode.1 hloNode.2 htop0
  · let r2 := bgsMergeCheckD.res.toState r1
    have hr2 : Segment h r1 r2 ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsMergeCheckD (s := r1)
      (signSlice_code (by decide) (by decide) (by decide)) ((hr1Pc.trans (if_neg hri0)) ▸ SymState.init_toState r1) trivial)
    have hr2Pc : r2.pc = if d = 0 then 0x18ac else 0x18b4 := by
      change (if s.getReg .x19 != 0#64 then (0x18b4 : Word) else 0x18ac) = _
      rw [hs.depthReg]
      by_cases hd0 : d = 0
      · subst d; rfl
      · simp [hd0, word_neNat (hd.trans (by decide)) (by decide) hd0]
    by_cases hd0 : d = 0
    · let r3 := bgsMergeReadTop.res.toState r2
      have hr3 : Segment h r2 r3 ⟨2, 2, 0, 0⟩ :=
        Segment.ordinary h (hashBasesSteps bgsMergeReadTop (s := r2) (hr2Pc.trans (if_pos hd0)) rfl rfl trivial)
      have htop1 : r3.getReg .x13 = topBit64 node.2.2 := by
        unfold node bgsMergeOut; rw [if_pos ⟨hri0, hd0⟩]
        exact hashTopWord ans
      exact finish r3 _ ((hr1.trans hr2).trans hr3) (by decide) rfl rfl
        hs.treeReg hs.roundReg hs.ownerReg hs.depthReg hs.parent hs.countReg rfl rfl
        hloNode.1 hloNode.2 htop1
    · have htop0 : r2.getReg .x13 = topBit64 node.2.2 := by
        unfold node bgsMergeOut; rw [if_neg (fun h' => hd0 h'.2)]; rfl
      exact finish r2 _ (hr1.trans hr2) (by decide) (hr2Pc.trans (if_neg hd0)) rfl
        hs.treeReg hs.roundReg hs.ownerReg hs.depthReg hs.parent hs.countReg rfl rfl
        hloNode.1 hloNode.2 htop0

private def BgsFoldRow (s : MachineState) (count pos : Nat) (children parents : Nat → Node129) : Prop :=
  ∀ i < 2 * count, MemNode129 s (0x4000 + 32 * i) (if i < pos then parents i else children i)

private theorem BgsFoldRow.next {s t : MachineState} {count pos : Nat} {children parents : Nat → Node129}
    (_hi : pos < count) (hc : count ≤ 32) (hrow : BgsFoldRow s count pos children parents)
    (hnode : MemNode129 t (0x4000 + 32 * pos) (parents pos))
    (hf : Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * pos ∨
      a = 0x4000 + 32 * pos + 8 ∨ a = 0x4000 + 32 * pos + 16)) :
    BgsFoldRow t count (pos + 1) children parents := by
  intro i hj
  by_cases he : i = pos
  · subst i; simpa only [if_pos (Nat.lt_succ_self _)] using hnode
  · have hl : i < pos + 1 ↔ i < pos := by omega
    simp only [hl]
    have hb : 0x4000 + 32 * i + 16 < 0x4800 := by omega
    apply hf.node129 (hb.trans (by decide)) _ _ _ (hrow i hj)
    all_goals unfold guardScratch; omega

/-- Merge a row of BGS children (selective wide output when `ri ≠ 0 ∧ d = 0`). -/
theorem bgsMergeRow (h : Hash) (tree : Word) (ri ow d count : Nat) (s : MachineState)
    (hs : BgsMergeReady tree ri ow d 0 count s) (hpc : s.pc = 0x1818)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hc : count ≤ 32)
    (children : Nat → Node129) (hm : NodeRow129 s 0x4000 (2 * count) children) :
    let parents := fun i => bgsMergeOut ri d (h (reqBgsMerge ri ow d i tree (children (2 * i)) (children (2 * i + 1))))
    ∃ t c, Segment h s t c ∧ c.Fits (47 * count + 1) (176 * count + 1) count count ∧
      t.pc = 0x18d4 ∧ t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧
      t.getReg .x18 = BitVec.ofNat 64 ow ∧ t.getReg .x19 = BitVec.ofNat 64 d ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      NodeRow129 t 0x4000 count parents ∧
      Frame s t (fun a => guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4000 + 32 * count)) := by
  let parents := fun i => bgsMergeOut ri d (h (reqBgsMerge ri ow d i tree (children (2 * i)) (children (2 * i + 1))))
  let writes := fun a => guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4000 + 32 * count)
  let inv := fun p t => BgsMergeReady tree ri ow d p count t ∧ t.pc = 0x1818 ∧
    BgsFoldRow t count p children parents ∧ Frame s t writes
  have step (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 47 176 1 1 ∧ inv (i + 1) u := by
    have hl := ht.2.2.1 (2 * i) (by omega)
    have hr' := ht.2.2.1 (2 * i + 1) (by omega)
    rw [if_neg (by omega : ¬ 2 * i < i)] at hl
    rw [if_neg (by omega : ¬ 2 * i + 1 < i)] at hr'
    obtain ⟨u, c, hu, hcost, hpc', hready, hnode, hf⟩ :=
      bgsMergeStep h tree ri ow d i count t ht.1 ht.2.1 hr ho hd hi hc _ _ hl hr'
    refine ⟨u, c, hu, hcost, hready, hpc', ht.2.2.1.next hi hc hnode hf, ht.2.2.2.trans (hf.weaken ?_)⟩
    intro a ha
    rcases ha with ha | ha | ha | ha
    · exact Or.inl ha
    all_goals exact Or.inr ⟨by omega, by omega⟩
  have init : inv 0 s := ⟨hs, hpc, by intro i hi; simpa using hm i hi, Frame.refl _ _⟩
  obtain ⟨u, c, hu, hcost, hdone⟩ := countedLoop h inv 47 176 1 1 step s init
  let t := bgsMergeBranch.res.toState u
  have hpt : t.pc = 0x18d4 :=
    (bgsMergeBranch_pc u count count hdone.1.parent hdone.1.countReg le_rfl hc).trans (if_neg (Nat.lt_irrefl _))
  have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsMergeBranch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.2.1 ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_, hpt, hdone.1.treeReg, hdone.1.roundReg, hdone.1.ownerReg,
    hdone.1.depthReg, hdone.1.inputBase, hdone.1.outputBase, ?_, hdone.2.2.2⟩
  · simpa only [Nat.one_mul, Nat.add_zero] using hcost.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro j hj
    have hm := hdone.2.2.1 j (by omega)
    rw [if_pos hj] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩

/-! ### Edge Row (`0x16f8..0x1818`) -/

shrincs_block bgsEdgeIndexBranch := symRunAux {} (signSlice 0x16f8 1) 0x16f8 1 SymState.init
shrincs_block bgsEdgeLoad := pathRun {} Images.signImage 0x1718 8 0x16fc SymState.init
shrincs_block bgsEdgeStore := pathRun {} Images.signImage 0x16f8 9 0x17f0 SymState.init
shrincs_block bgsMergeInit := pathRun {} Images.signImage 0x1818 3 0x1810 SymState.init

structure BgsEdgeRowState (tree : Word) (ri ow d i lim count sib capture target sig : Nat)
    (s : MachineState) : Prop where
  pc : s.pc = 0x16f8
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  indexReg : s.getReg .x24 = BitVec.ofNat 64 i
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  control : BgsEdgeControl ri lim count sib capture target sig s

private theorem bgsEdgeIndexBranch_pc (s : MachineState) (i count : Nat)
    (hi : s.getReg .x24 = BitVec.ofNat 64 i) (hc : s.getReg .x21 = BitVec.ofNat 64 count)
    (hib : i ≤ count) (hcb : count ≤ 64) :
    (bgsEdgeIndexBranch.res.toState s).pc = if i < count then 0x16fc else 0x1810 := by
  change (if !BitVec.ult (s.getReg .x24) (s.getReg .x21) then (0x1810 : Word) else 0x16fc) = _
  have hb : count < 2 ^ 64 := hcb.trans_lt (by decide)
  rw [hi, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hib.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsEdgeStore_mem (s : MachineState) (i : Nat) (node : Node129)
    (hi : s.getReg .x24 = BitVec.ofNat 64 i) (hb : i < 64)
    (hlo : s.getReg .x25 = node.1) (hhigh : s.getReg .x26 = node.2.1) (htop : s.getReg .x13 = topBit64 node.2.2) :
    let dst := 0x4000 + 32 * i
    let t := bgsEdgeStore.res.toState s
    bgsEdgeStore.res.obligs s ∧ MemNode129 t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * i
  have ha (off : Nat) : (s.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (dst + off) := by
    simpa only [dst, Nat.reducePow, Nat.mul_comm i 32] using bgsMergeAddress s i 5 off hi
  have h0 : (s.getReg .x24 <<< 5) + 0x4000 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x24 <<< 5) + 0x4008 = BitVec.ofNat 64 (dst + 8) := ha 8
  have h16 : (s.getReg .x24 <<< 5) + 0x4010 = BitVec.ofNat 64 (dst + 16) := ha 16
  constructor
  · change accessValid ((s.getReg .x24 <<< 5) + 0x4010) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4008) 8 = true ∧ accessValid ((s.getReg .x24 <<< 5) + 0x4000) 8 = true
    rw [h16, h8, h0]
    have hlen : dst + 24 ≤ 0x4800 := by dsimp [dst]; omega
    exact ⟨word_access (hlen.trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 16 ≤ 0x4800 by omega).trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 8 ≤ 0x4800 by omega).trans (by decide)) (by dsimp [dst]; omega)⟩
  · apply nodeStore129 (show dst + 16 < 2 ^ 64 from (show dst + 16 < 0x4800 by dsimp [dst]; omega).trans (by decide))
    intro a
    change (if a = (s.getReg .x24 <<< 5) + 0x4010 then s.getReg .x13
      else if a = (s.getReg .x24 <<< 5) + 0x4008 then s.getReg .x26
      else if a = (s.getReg .x24 <<< 5) + 0x4000 then s.getReg .x25 else s.getMem a) = _
    rw [h16, h8, h0, hlo, hhigh, htop]

private def edgeRowStepWrites (ow i target sib dst : Nat) (a : Nat) : Prop :=
  guardScratch a ∨ (ow = target ∧ i = sib ∧ guardWrites dst a) ∨
    a = 0x4000 + 32 * i ∨ a = 0x4000 + 32 * i + 8 ∨ a = 0x4000 + 32 * i + 16

private theorem bgsEdgeRowStep (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d i lim count sib capture target sig pos : Nat) (node : Node129)
    (hs : BgsEdgeRowState tree ri ow d i lim count sib capture target sig s)
    (hn : MemNode129 s (0x4000 + 32 * i) node)
    (hpos : ow = target → i = sib → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8) (ho : ow < 64) (hd : d < Spec.bgsDepth ri)
    (hi : i < count) (hcount : count ≤ 64) (hsib : sib < count) (htarget : target < 64)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let edge := Spec.bgsEdgeChainF h ri ow d i tree node 0
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (54 * lim + 39) (183 * lim + 39) lim lim ∧
      BgsEdgeRowState tree ri ow d (i + 1) lim count sib capture target sig t ∧
      MemNode129 t (0x4000 + 32 * i) (edge lim) ∧
      (ow = target → i = sib → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) pos wide (edge capture)) ∧
      Frame s t (edgeRowStepWrites ow i target sib (bgsEdgeDst sig ri d)) := by
  let b := bgsEdgeIndexBranch.res.toState s
  let u := bgsEdgeLoad.res.toState b
  let edge := Spec.bgsEdgeChainF h ri ow d i tree node 0
  have hsmall := hi.trans_le hcount
  have hbpc : b.pc = 0x16fc := (bgsEdgeIndexBranch_pc s i count hs.indexReg hs.control.countReg hi.le hcount).trans (if_pos hi)
  have hsb := Segment.ordinary h (signBlockSteps bgsEdgeIndexBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have ha' (off : Nat) : (b.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (0x4000 + 32 * i + off) := by
    simpa only [Nat.reducePow, Nat.mul_comm i 32] using bgsMergeAddress b i 5 off hs.indexReg
  have h0 : (b.getReg .x24 <<< 5) + 0x4000 = BitVec.ofNat 64 (0x4000 + 32 * i) := ha' 0
  have h8 : (b.getReg .x24 <<< 5) + 0x4008 = BitVec.ofNat 64 (0x4000 + 32 * i + 8) := ha' 8
  have h16 : (b.getReg .x24 <<< 5) + 0x4010 = BitVec.ofNat 64 (0x4000 + 32 * i + 16) := ha' 16
  have hob : bgsEdgeLoad.res.obligs b := by
    change accessValid ((b.getReg .x24 <<< 5) + 0x4010) 8 = true ∧
      accessValid ((b.getReg .x24 <<< 5) + 0x4008) 8 = true ∧ accessValid ((b.getReg .x24 <<< 5) + 0x4000) 8 = true
    rw [h16, h8, h0]
    exact ⟨word_access (by change 0x4000 + 32 * i + 16 + 8 ≤ 16777216; omega) (by omega),
      word_access (by change 0x4000 + 32 * i + 8 + 8 ≤ 16777216; omega) (by omega),
      word_access (by change 0x4000 + 32 * i + 8 ≤ 16777216; omega) (by omega)⟩
  have hbu := Segment.ordinary h (blockSteps bgsEdgeLoad hbpc hob)
  have hlo : u.getReg .x25 = node.1 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4000) = _; rw [h0]; exact hn.1
  have hhigh : u.getReg .x26 = node.2.1 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4008) = _; rw [h8]; exact hn.2.1
  have htop : u.getReg .x13 = topBit64 node.2.2 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4010) = _; rw [h16]; exact hn.2.2
  obtain ⟨v, c, huv, hcost, hvpc, hv, hc, hsave, hfv⟩ :=
    bgsEdgeLoop h u tree ri ow d i lim count sib capture target sig pos node rfl
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, rfl, hlo, hhigh, htop, hs.inputBase, hs.outputBase⟩
      ⟨hs.control.limitReg, hs.control.countReg, hs.control.sibling, hs.control.captureReg, hs.control.targetMem,
        hs.control.sigMem, hs.control.maxDepth⟩ hpos hposLt hlim hcap hr hsmall (hsib.trans_le hcount) ho htarget hd ha hb
  let t := bgsEdgeStore.res.toState v
  obtain ⟨hobl, hnode, hft⟩ := bgsEdgeStore_mem v i (edge lim) hv.indexReg hsmall hv.currentLo hv.currentHi hv.currentTop
  have hvt := Segment.ordinary h (blockSteps bgsEdgeStore hvpc hobl)
  have hidx : t.getReg .x24 = BitVec.ofNat 64 (i + 1) := by
    change v.getReg .x24 + 1 = _; rw [hv.indexReg]; exact word_addNat i 1
  have hctl : BgsEdgeControl ri lim count sib capture target sig t := ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg,
    (hft 0x2458 (by decide) (by omega)).trans hc.targetMem, (hft 0x2468 (by decide) (by omega)).trans hc.sigMem,
    (hft 0x24b8 (by decide) (by omega)).trans hc.maxDepth⟩
  have hf : Frame s t (edgeRowStepWrites ow i target sib (bgsEdgeDst sig ri d)) :=
    (hfv.weaken (fun a hw => hw.elim Or.inl (fun h => Or.inr (Or.inl h)))).trans
      (hft.weaken (fun a hw => Or.inr (Or.inr hw)))
  refine ⟨t, _, ((hsb.trans hbu).trans huv).trans hvt, ?_,
    ⟨rfl, hv.treeReg, hv.roundReg, hv.ownerReg, hv.depthReg, hidx, hv.inputBase, hv.outputBase, hctl⟩,
    hnode, ?_, hf⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hcost
    exact ⟨by change 8 + c.steps + 8 ≤ _; omega, by change 8 + c.cycles + 8 ≤ _; omega,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h2,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h3⟩
  · intro how hsi
    have hb' : bgsEdgeDst sig ri d + 8 < 2 ^ 64 := (show bgsEdgeDst sig ri d + 8 < 0x1000 by omega).trans (by decide)
    have hs' := hsave how hsi
    exact ⟨hft.node hb' (by omega) (by omega) hs'.node,
      (hft 0x2408 (by decide) (by omega)).trans hs'.top,
      (hft 0x24c8 (by decide) (by omega)).trans hs'.posMem⟩

private def edgeRowWrites (ow target dst : Nat) (a : Nat) : Prop :=
  guardScratch a ∨ (ow = target ∧ guardWrites dst a) ∨ (0x4000 ≤ a ∧ a < 0x4800)

/-- Extend each child along its edge and initialize the parent merge row. -/
theorem bgsEdgeRow (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d lim count sib capture target sig pos : Nat) (children : Nat → Node129)
    (hs : BgsEdgeRowState tree ri ow d 0 lim (2 * count) sib capture target sig s)
    (hm : NodeRow129 s 0x4000 (2 * count) children)
    (hpos : ow = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8) (ho : ow < 64) (hd : d < Spec.bgsDepth ri)
    (hcount : count ≤ 32) (hsib : sib < 2 * count) (htarget : target < 64)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let edge := fun i => Spec.bgsEdgeChainF h ri ow d i tree (children i) 0
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits ((54 * lim + 39) * (2 * count) + 3)
        ((183 * lim + 39) * (2 * count) + 3) (lim * (2 * count)) (lim * (2 * count)) ∧
      t.pc = 0x1818 ∧ BgsMergeReady tree ri ow d 0 count t ∧ NodeRow129 t 0x4000 (2 * count) (fun i => edge i lim) ∧
      (ow = target → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) pos wide (edge sib capture)) ∧
      Frame s t (edgeRowWrites ow target (bgsEdgeDst sig ri d)) := by
  let edge := fun i => Spec.bgsEdgeChainF h ri ow d i tree (children i) 0
  let wide := decide (capture % 2 = 1)
  let dst := bgsEdgeDst sig ri d
  let ready := fun i t => BgsEdgeRowState tree ri ow d i lim (2 * count) sib capture target sig t ∧
    NodeRow129 t 0x4000 (2 * count) (fun j => if j < i then edge j lim else children j) ∧
    (ow = target → sib < i → EdgeSaved t dst (s.getMem 0x2408) pos wide (edge sib capture)) ∧
    (i ≤ sib → MemWord t 0x2408 (s.getMem 0x2408) ∧ (ow = target → MemWord t 0x24c8 (BitVec.ofNat 64 pos))) ∧
    Frame s t (edgeRowWrites ow target dst)
  have hc : 2 * count ≤ 64 := by omega
  have advance (i : Nat) (t : MachineState) (hi : i < 2 * count) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits (54 * lim + 39) (183 * lim + 39) lim lim ∧ ready (i + 1) u := by
    have hn : MemNode129 t (0x4000 + 32 * i) (children i) := by
      simpa only [if_neg (Nat.lt_irrefl i)] using ht.2.1 i hi
    obtain ⟨u, c, hu, hco, hr', hn', hsave, hf⟩ := bgsEdgeRowStep h t tree ri ow d i lim (2 * count) sib capture target sig pos
      (children i) ht.1 hn (fun how hsi => (ht.2.2.2.1 (by omega)).2 how) hposLt
      hlim hcap hr ho hd hi hc hsib htarget ha hb
    refine ⟨u, c, hu, hco, hr', ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases he : j = i
      · subst j; simpa only [if_pos (Nat.lt_succ_self _)] using hn'
      · have htst : j < i + 1 ↔ j < i := by omega
        simp only [htst]
        have hbound : 0x4000 + 32 * j + 16 < 2 ^ 64 := (show 0x4000 + 32 * j + 16 < 0x4800 by omega).trans (by decide)
        apply hf.node129 hbound _ _ _ (ht.2.1 j hj)
        all_goals unfold edgeRowStepWrites guardScratch guardWrites; omega
    · intro how hidx
      by_cases he : i = sib
      · have hmem : t.getMem 0x2408 = s.getMem 0x2408 := (ht.2.2.2.1 (by omega)).1
        simpa only [he, hmem] using hsave how he
      · have hbound : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
        have hprev := ht.2.2.1 how (by omega)
        exact ⟨hf.node hbound (by unfold edgeRowStepWrites guardScratch guardWrites; omega)
          (by unfold edgeRowStepWrites guardScratch guardWrites; omega) hprev.node,
          (hf 0x2408 (by decide) (by unfold edgeRowStepWrites guardScratch guardWrites; omega)).trans hprev.top,
          (hf 0x24c8 (by decide) (by unfold edgeRowStepWrites guardScratch guardWrites; omega)).trans hprev.posMem⟩
    · intro hbefore
      exact ⟨(hf 0x2408 (by decide) (by unfold edgeRowStepWrites guardScratch guardWrites; omega)).trans (ht.2.2.2.1 (by omega)).1,
        fun how => (hf 0x24c8 (by decide) (by unfold edgeRowStepWrites guardScratch guardWrites; omega)).trans ((ht.2.2.2.1 (by omega)).2 how)⟩
    · intro a hw
      rcases hw with hw | ⟨he, _, hw⟩ | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨he, hw⟩)
      all_goals exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hinit : ready 0 s := by
    refine ⟨hs, ?_, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => ⟨rfl, hpos⟩, Frame.refl _ _⟩
    intro j hj; simpa only [Nat.not_lt_zero, if_false] using hm j hj
  obtain ⟨t, c, ht, hcost, hinv⟩ := countedLoop h ready _ _ _ _ advance s hinit
  let u := bgsEdgeIndexBranch.res.toState t
  have hupc : u.pc = 0x1810 := (bgsEdgeIndexBranch_pc t _ _ hinv.1.indexReg hinv.1.control.countReg le_rfl hc).trans
    (if_neg (Nat.lt_irrefl _))
  have htu := Segment.ordinary h (signBlockSteps bgsEdgeIndexBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hinv.1.pc ▸ SymState.init_toState t) trivial)
  let v := bgsMergeInit.res.toState u
  have huv := Segment.ordinary h (blockSteps bgsMergeInit hupc trivial)
  have hcnt : v.getReg .x21 = BitVec.ofNat 64 count := by
    change u.getReg .x21 >>> 1 = _
    rw [show u.getReg .x21 = _ from hinv.1.control.countReg, word_ushift_ofNat _ _ (hc.trans_lt (by decide : 64 < 2 ^ 64))]
    congr 1; omega
  refine ⟨v, _, (ht.trans htu).trans huv, ?_, rfl,
    ⟨hinv.1.treeReg, hinv.1.roundReg, hinv.1.ownerReg, hinv.1.depthReg, rfl, hcnt, hinv.1.inputBase, hinv.1.outputBase⟩,
    ?_, ?_, hinv.2.2.2.2⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hcost
    exact ⟨by change c.steps + 1 + 2 ≤ _; omega, by change c.cycles + 1 + 2 ≤ _; omega,
      by simpa only [Cost.add, Nat.add_zero] using h2, by simpa only [Cost.add, Nat.add_zero] using h3⟩
  · intro j hj
    have hn := hinv.2.1 j hj; simp only [if_pos hj] at hn
    exact ⟨hn.1, hn.2.1, hn.2.2⟩
  · intro how
    have hn := hinv.2.2.1 how hsib
    exact ⟨⟨hn.node.1, hn.node.2⟩, hn.top, hn.posMem⟩

/-! ### Depth Fold (`0x169c..0x18e0`) -/

private def bgsDepthEntry (d : Fin 6) : SymState :=
  { SymState.init with regs := (SymState.init.regs.set .x19 (.c (BitVec.ofNat 64 d.val))).set .x20 (.c 5) }

shrincs_block bgsDepthKind := symRunAux {} (signSlice 0x16a4 3) 0x16a4 3 SymState.init
shrincs_block bgsLong0 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 0)
shrincs_block bgsLong1 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 1)
shrincs_block bgsLong2 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 2)
shrincs_block bgsLong3 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 3)
shrincs_block bgsLong4 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 4)
shrincs_block bgsLong5 := pathRun {} Images.signImage 0x16f8 25 0x16b4 (bgsDepthEntry 5)
shrincs_block bgsShort0 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 0)
shrincs_block bgsShort1 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 1)
shrincs_block bgsShort2 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 2)
shrincs_block bgsShort3 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 3)
shrincs_block bgsShort4 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 4)
shrincs_block bgsShort5 := pathRun {} Images.signImage 0x16f8 25 0x16b0 (bgsDepthEntry 5)
shrincs_block bgsDepthBranch := symRunAux {} (signSlice 0x18d4 1) 0x18d4 1 SymState.init
shrincs_block bgsDepthAdvance := pathRun {} Images.signImage 0x16a4 3 0x18d8 SymState.init
shrincs_block bgsFirstDepth := pathRun {} Images.signImage 0x16a4 3 0x169c SymState.init

private def bgsDepthResult (short : Bool) (d : Fin 6) : Result :=
  if short then ![bgsShort0.res, bgsShort1.res, bgsShort2.res, bgsShort3.res, bgsShort4.res, bgsShort5.res] d
  else ![bgsLong0.res, bgsLong1.res, bgsLong2.res, bgsLong3.res, bgsLong4.res, bgsLong5.res] d

private theorem bgsDepth_checked (short : Bool) (d : Fin 6) :
    pathRun {} Images.signImage 0x16f8 25 (if short then 0x16b0 else 0x16b4) (bgsDepthEntry d) =
      some (bgsDepthResult short d) := by
  cases short
  · fin_cases d
    · exact bgsLong0
    · exact bgsLong1
    · exact bgsLong2
    · exact bgsLong3
    · exact bgsLong4
    · exact bgsLong5
  · fin_cases d
    · exact bgsShort0
    · exact bgsShort1
    · exact bgsShort2
    · exact bgsShort3
    · exact bgsShort4
    · exact bgsShort5

def edgeSibling (ri leaf d : Nat) : Nat := (leaf / 2 ^ (Spec.bgsDepth ri - 1 - d)) ^^^ 1

private theorem edgeSibling_bound (ri leaf d : Nat) (hd : d < Spec.bgsDepth ri)
    (h : leaf < 2 ^ Spec.bgsDepth ri) : edgeSibling ri leaf d < 2 * 2 ^ d := by
  have he : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  rw [← he]
  apply sibling_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← pow_add, show d + 1 + (Spec.bgsDepth ri - 1 - d) = Spec.bgsDepth ri by omega]
  exact h

def bgsExponentAddr (ri d : Nat) : Nat :=
  if d = Spec.bgsDepth ri then 0x2310 else 0x22e0 + 8 * d

structure BgsOwnerMeta (ri target leaf sig : Nat) (e : Nat → Nat) (s : MachineState) : Prop where
  targetMem : MemWord s 0x2458 (BitVec.ofNat 64 target)
  leafMem : MemWord s 0x2460 (BitVec.ofNat 64 leaf)
  sigMem : MemWord s 0x2468 (BitVec.ofNat 64 sig)
  maxDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (Spec.bgsDepth ri - 1))
  exponents : ∀ d ≤ Spec.bgsDepth ri, MemWord s (bgsExponentAddr ri d) (BitVec.ofNat 64 (e d))

theorem bgsDepth_le (ri : Nat) : Spec.bgsDepth ri ≤ 6 := by unfold Spec.bgsDepth; split <;> decide

theorem bgsDepth_pos (ri : Nat) : 0 < Spec.bgsDepth ri := by unfold Spec.bgsDepth; split <;> decide

theorem exponentAddr_range (ri d : Nat) (hd : d ≤ Spec.bgsDepth ri) :
    0x22e0 ≤ bgsExponentAddr ri d ∧ bgsExponentAddr ri d < 0x2318 := by
  have := bgsDepth_le ri; unfold bgsExponentAddr; split <;> omega

theorem BgsOwnerMeta.preserved {s t : MachineState} {ri target leaf sig : Nat} {e : Nat → Nat}
    {writes : Nat → Prop} (hm : BgsOwnerMeta ri target leaf sig e s) (hf : Frame s t writes)
    (h0 : ¬ writes 0x2458) (h1 : ¬ writes 0x2460) (h2 : ¬ writes 0x2468) (h3 : ¬ writes 0x24b8)
    (h4 : ∀ a, 0x22e0 ≤ a → a < 0x2318 → ¬ writes a) : BgsOwnerMeta ri target leaf sig e t := by
  refine ⟨(hf _ (by decide) h0).trans hm.targetMem, (hf _ (by decide) h1).trans hm.leafMem,
    (hf _ (by decide) h2).trans hm.sigMem, (hf _ (by decide) h3).trans hm.maxDepth, ?_⟩
  intro d hd
  have hb := exponentAddr_range ri d hd
  exact (hf _ (hb.2.trans (by decide)) (h4 _ hb.1 hb.2)).trans (hm.exponents d hd)

structure BgsDepthState (tree : Word) (ri ow d : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x16a4
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private theorem bgsDepthEntry_toState (s : MachineState) (d : Fin 6) (pc : Word) (hp : s.pc = pc)
    (hd : s.getReg .x19 = BitVec.ofNat 64 d.val) (h20 : s.getReg .x20 = 5) :
    (bgsDepthEntry d).toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> first | rfl | exact hd.symm | exact h20.symm

private theorem bgsDepth_start (h : Hash) (s : MachineState) (tree : Word) (ri ow target leaf sig : Nat)
    (d : Fin 6) (e : Nat → Nat) (hr : ri < 8) (hd : d.val < Spec.bgsDepth ri)
    (hs : BgsDepthState tree ri ow d.val s)
    (hm : BgsOwnerMeta ri target leaf sig e s) (hl : leaf < 2 ^ Spec.bgsDepth ri)
    (he : e d.val ≤ Spec.bgsCAt ri d.val) :
    ∃ t c, Segment h s t c ∧ c.Fits 28 28 0 0 ∧
      BgsEdgeRowState tree ri ow d.val 0 (Spec.bgsCAt ri d.val) (2 * 2 ^ d.val) (edgeSibling ri leaf d.val)
        (Spec.bgsCAt ri d.val - e d.val) target sig t ∧ Frame s t (fun _ => False) := by
  let short := decide (ri = 7)
  let u := bgsDepthKind.res.toState s
  let t := (bgsDepthResult short d).toState u
  let pc : Word := if short then 0x16b0 else 0x16b4
  have hu : Segment h s u ⟨3, 3, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsDepthKind (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hp : u.pc = pc := by
    change (if s.getReg .x9 != 7#64 then (0x16b4 : Word) else 0x16b0) = _
    rw [hs.roundReg]
    by_cases h7 : ri = 7
    · subst ri; rfl
    · have hne := word_neNat (hr.trans (by decide)) (by decide : 7 < 2 ^ 64) h7
      simp [pc, short, h7, hne]
  have hob : (bgsDepthResult short d).obligs u := by
    unfold short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> trivial
  have hseg := (pathRun_sound {} Images.signImage 0x16f8 u _ _ _ _ (bgsDepth_checked short d)
    ((Oblig.all_iff u _).mp hob)).1
  rw [bgsDepthEntry_toState u d pc hp hs.depthReg rfl] at hseg
  let lim := Spec.bgsCAt ri d.val
  have hD := bgsDepth_le ri
  have hsib : t.getReg .x22 = (u.getMem 0x2460#64 >>> ((u.getMem 0x24b8#64 - BitVec.ofNat 64 d.val).toNat % 64)) ^^^ 1 := by
    unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;>
      simp only [BitVec.sub_eq_add_neg, show -(0#64 : Word) = 0#64 from by decide,
        show u.getMem 0x24b8#64 + 0#64 = u.getMem 0x24b8#64 from add_zero _] <;> rfl
  have hdsub : u.getMem 0x24b8#64 - BitVec.ofNat 64 d.val = BitVec.ofNat 64 (Spec.bgsDepth ri - 1 - d.val) := by
    rw [show u.getMem 0x24b8#64 = _ from hm.maxDepth]
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel (by omega : d.val ≤ Spec.bgsDepth ri - 1)]
  have hsib' : t.getReg .x22 = BitVec.ofNat 64 (edgeSibling ri leaf d.val) := by
    have hh : Spec.bgsDepth ri - 1 - d.val < 64 := by omega
    have hlf : leaf < 2 ^ 64 := hl.trans_le (Nat.pow_le_pow_right (by decide) (hD.trans (by decide)))
    rw [hsib, show u.getMem 0x2460#64 = _ from hm.leafMem, hdsub,
      word_toNat_of_lt _ (hh.trans (by decide)), Nat.mod_eq_of_lt hh, word_ushift_ofNat _ _ hlf]
    unfold edgeSibling
    exact word_xor_ofNat _ _ ((Nat.div_le_self _ _).trans_lt hlf) (by decide)
  have hlimit : t.getReg .x20 = BitVec.ofNat 64 lim := by
    by_cases h7 : ri = 7
    · have dd : d.val < 5 := by simpa [Spec.bgsDepth, h7] using hd
      fin_cases d
      all_goals first | exact False.elim (Nat.lt_irrefl _ dd) | (simp [t, short, lim, Spec.bgsCAt, h7]; rfl)
    · fin_cases d <;> simp [t, short, lim, Spec.bgsCAt, h7] <;> rfl
  have he0 : t.getReg .x23 = t.getReg .x20 - u.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d.val)) := by
    unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> rfl
  have hcap : t.getReg .x23 = BitVec.ofNat 64 (lim - e d.val) := by
    have hf := hm.exponents d.val hd.le
    rw [bgsExponentAddr, if_neg (Nat.ne_of_lt hd)] at hf
    rw [he0, hlimit, show u.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d.val)) = _ from hf]
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel he]
  have hready : BgsEdgeRowState tree ri ow d.val 0 lim (2 * 2 ^ d.val) (edgeSibling ri leaf d.val)
      (lim - e d.val) target sig t := by
    unfold t short at *
    generalize decide (ri = 7) = b at *
    cases b <;> fin_cases d <;>
      exact ⟨rfl, hs.treeReg, hs.roundReg, hs.ownerReg, rfl, rfl, hs.inputBase, hs.outputBase,
        ⟨hlimit, rfl, hsib', hcap, hm.targetMem, hm.sigMem, hm.maxDepth⟩⟩
  have hfit : (⟨(bgsDepthResult short d).steps, (bgsDepthResult short d).cycles, 0, 0⟩ : Cost).Fits 25 25 0 0 := by
    unfold short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> decide
  refine ⟨t, _, hu.trans (Segment.ordinary h hseg), (show (⟨3, 3, 0, 0⟩ : Cost).Fits 3 3 0 0 from by decide).add hfit, hready, ?_⟩
  intro a _ _
  unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> rfl

private def bgsDepthCost (ri d : Nat) : Cost :=
  let n := 2 ^ d
  let lim := Spec.bgsCAt ri d
  let hashes := lim * (2 * n) + n
  ⟨(54 * lim + 39) * (2 * n) + 47 * n + 35,
    (183 * lim + 39) * (2 * n) + 176 * n + 35, hashes, hashes⟩

private def depthWrites (ow target sig ri d a : Nat) : Prop :=
  guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨ (ow = target ∧ guardWrites (bgsEdgeDst sig ri d) a)

private theorem bgsDepthBranch_pc (s : MachineState) (d : Fin 6) (hd : s.getReg .x19 = BitVec.ofNat 64 d.val) :
    (bgsDepthBranch.res.toState s).pc = if d.val = 0 then 0x18e0 else 0x18d8 := by
  change (if s.getReg .x19 == 0 then (0x18e0 : Word) else 0x18d8) = _
  rw [hd]; fin_cases d <;> rfl

def bgsSavedEdge (h : Hash) (seed : Node) (tree : Word) (ri ow leaf : Nat)
    (children : Nat → Node129) (e : Nat → Nat) (d : Nat) : Node129 :=
  let i := edgeSibling ri leaf d
  Spec.bgsEdgeChainF h ri ow d i tree (Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1) i)
    0 (Spec.bgsCAt ri d - e d)

theorem bgsDepth_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow target leaf sig pos : Nat)
    (d : Fin 6) (e : Nat → Nat) (seed : Node) (children : Nat → Node129)
    (hs : BgsDepthState tree ri ow d.val s) (hm : BgsOwnerMeta ri target leaf sig e s)
    (hrow : NodeRow129 s 0x4000 (2 * 2 ^ d.val) (Spec.bgsOwnerNodeF h seed tree ri ow children (d.val + 1)))
    (hpos : ow = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hr : ri < 8) (ho : ow < 64) (htarget : target < 64)
    (hd : d.val < Spec.bgsDepth ri) (hl : leaf < 2 ^ Spec.bgsDepth ri)
    (he : e d.val ≤ Spec.bgsCAt ri d.val) (ha : sig % 8 = 0) (hb : sig + 112 ≤ 0x1000) :
    let cost := bgsDepthCost ri d.val
    let saved := bgsSavedEdge h seed tree ri ow leaf children e d.val
    let wide := decide ((Spec.bgsCAt ri d.val - e d.val) % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧
      (if d.val = 0 then t.pc = 0x18e0 else BgsDepthState tree ri ow (d.val - 1) t) ∧
      t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧ t.getReg .x18 = BitVec.ofNat 64 ow ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      NodeRow129 t 0x4000 (2 ^ d.val) (Spec.bgsOwnerNodeF h seed tree ri ow children d.val) ∧
      (ow = target → EdgeSaved t (bgsEdgeDst sig ri d.val) (s.getMem 0x2408) pos wide saved) ∧
      Frame s t (depthWrites ow target sig ri d.val) := by
  let lim := Spec.bgsCAt ri d.val
  let child := Spec.bgsOwnerNodeF h seed tree ri ow children (d.val + 1)
  have hD := bgsDepth_le ri
  have hcount : 2 ^ d.val ≤ 32 := by fin_cases d <;> decide
  have hlim : lim ≤ 10 := by
    by_cases h7 : ri = 7
    · have dd : d.val < 5 := by simpa [Spec.bgsDepth, h7] using hd
      fin_cases d <;> first | exact False.elim (Nat.lt_irrefl _ dd) | simp [lim, Spec.bgsCAt, h7, bgsC5]
    · fin_cases d <;> simp [lim, Spec.bgsCAt, h7, bgsC6]
  have hdBound : bgsEdgeDst sig ri d.val + 16 ≤ 0x1000 := by unfold bgsEdgeDst; omega
  obtain ⟨u, cu, hu, hcu, hready, hfu⟩ := bgsDepth_start h s tree ri ow target leaf sig d e hr hd hs hm hl he
  have hurow : NodeRow129 u 0x4000 (2 * 2 ^ d.val) child := by
    intro j hj
    exact hfu.node129 ((show 0x4000 + 32 * j + 16 < 0x4800 by omega).trans (by decide))
      (by simp) (by simp) (by simp) (hrow j hj)
  have hposU : ow = target → MemWord u 0x24c8 (BitVec.ofNat 64 pos) :=
    fun how => (hfu 0x24c8 (by decide) (by simp)).trans (hpos how)
  obtain ⟨v, cv, huv, hcv, hpv, hv, hvr, hsave, hfv⟩ := bgsEdgeRow h u tree ri ow d.val lim (2 ^ d.val)
    (edgeSibling ri leaf d.val) (lim - e d.val) target sig pos child hready hurow hposU hposLt
    hlim (Nat.sub_le _ _) hr ho hd hcount (edgeSibling_bound ri leaf d.val hd hl) htarget ha hdBound
  obtain ⟨w, cw, hvw, hcw, hpw, htree, hri, how, hdepth, hi, ho', hwrow, hfw⟩ :=
    bgsMergeRow h tree ri ow d.val (2 ^ d.val) v hv hpv hr ho d.isLt hcount _ hvr
  have hwrow' : NodeRow129 w 0x4000 (2 ^ d.val) (Spec.bgsOwnerNodeF h seed tree ri ow children d.val) := by
    intro j hj
    rw [Spec.bgsOwnerNodeF, dif_neg (Nat.ne_of_lt hd), dif_pos hd]
    have hmw := hwrow j hj
    dsimp only [bgsMergeOut] at hmw ⊢
    by_cases hcond : ri ≠ 0 ∧ d.val = 0
    · have hj0 : j = 0 := by rw [hcond.2] at hj; omega
      rw [if_pos hcond] at hmw
      rw [if_pos ⟨hcond.1, hcond.2, hj0⟩]
      exact hmw
    · rw [if_neg hcond] at hmw
      rw [if_neg (fun h' => hcond ⟨h'.1, h'.2.1⟩)]
      exact hmw
  have hdAddr : bgsEdgeDst sig ri d.val + 8 < 2 ^ 64 :=
    (show bgsEdgeDst sig ri d.val + 8 < 0x1000 by omega).trans (by decide)
  have hwsave (how : ow = target) :
      EdgeSaved w (bgsEdgeDst sig ri d.val) (s.getMem 0x2408) pos (decide ((lim - e d.val) % 2 = 1))
        (bgsSavedEdge h seed tree ri ow leaf children e d.val) := by
    have hs' := hsave how
    have hm' : u.getMem 0x2408 = s.getMem 0x2408 := hfu 0x2408 (by decide) (by simp)
    rw [hm'] at hs'
    exact ⟨hfw.node hdAddr (by unfold guardScratch; omega) (by unfold guardScratch; omega) hs'.node,
      (hfw 0x2408 (by decide) (by unfold guardScratch; omega)).trans hs'.top,
      (hfw 0x24c8 (by decide) (by unfold guardScratch; omega)).trans hs'.posMem⟩
  have hf : Frame s w (depthWrites ow target sig ri d.val) := by
    apply ((hfu.weaken (fun _ h => False.elim h)).trans (hfv.weaken ?_)).trans (hfw.weaken ?_)
    · intro a ha'; exact ha'.elim Or.inl (fun h => Or.inr (h.elim Or.inr Or.inl))
    · intro a ha'; exact ha'.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1, by omega⟩))
  let x := bgsDepthBranch.res.toState w
  have hx : Segment h w x ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsDepthBranch (s := w)
    (signSlice_code (by decide) (by decide) (by decide)) (hpw ▸ SymState.init_toState w) trivial)
  have hpc := bgsDepthBranch_pc w d hdepth
  have hseg := ((hu.trans huv).trans hvw).trans hx
  have hcost0 := (hcu.add hcv).add hcw
  have hcost (q : Cost) (hq : q.Fits 3 3 0 0) :
      (((cu.add cv).add cw).add q).Fits (bgsDepthCost ri d.val).steps (bgsDepthCost ri d.val).cycles
        (bgsDepthCost ri d.val).blocks (bgsDepthCost ri d.val).calls := by
    obtain ⟨h0, h1, h2, h3⟩ := hcost0.add hq
    exact ⟨by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega, by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega,
      by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega, by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega⟩
  by_cases hz : d.val = 0
  · exact ⟨x, _, hseg, hcost _ (by decide), by rw [if_pos hz]; exact hpc.trans (if_pos hz),
      htree, hri, how, hi, ho', fun j hj => ⟨(hwrow' j hj).1, (hwrow' j hj).2⟩,
      fun h => ⟨(hwsave h).node, (hwsave h).top, (hwsave h).posMem⟩, hf⟩
  · let t := bgsDepthAdvance.res.toState x
    have hxt : Segment h x t ⟨2, 2, 0, 0⟩ := Segment.ordinary h (blockSteps bgsDepthAdvance (hpc.trans (if_neg hz)) trivial)
    have htdep : t.getReg .x19 = BitVec.ofNat 64 (d.val - 1) := by
      change w.getReg .x19 + (-1 : Word) = _
      rw [hdepth]
      fin_cases d <;> first | rfl | exact False.elim (hz rfl)
    refine ⟨t, _, hseg.trans hxt, ?_, ?_, htree, hri, how, hi, ho',
      fun j hj => ⟨(hwrow' j hj).1, (hwrow' j hj).2⟩, fun h => ⟨(hwsave h).node, (hwsave h).top, (hwsave h).posMem⟩, hf⟩
    · have hh := hcost ⟨3, 3, 0, 0⟩ (by decide)
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩
    · rw [if_neg hz]
      exact ⟨rfl, htree, hri, how, htdep, hi, ho'⟩

private def bgsFoldCost (ri : Nat) : Nat → Cost
  | 0 => ⟨0, 0, 0, 0⟩
  | d + 1 => (bgsDepthCost ri d).add (bgsFoldCost ri d)

private def depthFoldWrites (ow target sig ri d a : Nat) : Prop :=
  guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨
    (ow = target ∧ (a = 0x2408 ∨ a = 0x24c8 ∨ bgsEdgeDst sig ri d ≤ a ∧ a < sig + 16 * (Spec.bgsDepth ri + 1)))

def edgeMaskPos (ri : Nat) (e : Nat → Nat) (edges : Nat → Node129) : Nat → Word × Nat → Word × Nat
  | 0, st => st
  | d + 1, (acc, pos) =>
      let wide := decide ((Spec.bgsCAt ri d - e d) % 2 = 1)
      edgeMaskPos ri e edges d (writeWideBit acc pos wide (edges d), nextWidePos pos wide)

theorem edgeMaskPos_snd_le (ri : Nat) (e : Nat → Nat) (edges : Nat → Node129) :
    ∀ n st, (edgeMaskPos ri e edges n st).2 ≤ st.2 + n := by
  intro n
  induction n with
  | zero => intro st; exact Nat.le_refl _
  | succ n ih =>
    intro ⟨acc, pos⟩
    dsimp only [edgeMaskPos]
    have h1 := ih (writeWideBit acc pos (decide ((Spec.bgsCAt ri n - e n) % 2 = 1)) (edges n),
      nextWidePos pos (decide ((Spec.bgsCAt ri n - e n) % 2 = 1)))
    unfold nextWidePos at h1 ⊢
    split_ifs at h1 ⊢ <;> omega

/-- Fold the owner tree and save the selected edge (plus dense wide bits) at every depth. -/
theorem bgsDepthFold (h : Hash) (tree : Word) (ri ow target leaf sig : Nat) (e : Nat → Nat)
    (seed : Node) (children : Nat → Node129)
    (hr : ri < 8) (ho : ow < 64) (htarget : target < 64) (hl : leaf < 2 ^ Spec.bgsDepth ri)
    (he : ∀ i < Spec.bgsDepth ri, e i ≤ Spec.bgsCAt ri i)
    (ha : sig % 8 = 0) (hb : sig + 112 ≤ 0x1000) :
    ∀ (d : Nat), d < Spec.bgsDepth ri → ∀ (pos : Nat), pos + (d + 1) ≤ 64 →
    ∀ (s : MachineState), BgsDepthState tree ri ow d s →
    BgsOwnerMeta ri target leaf sig e s →
    (ow = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) →
    NodeRow129 s 0x4000 (2 * 2 ^ d) (Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1)) →
    let cost := bgsFoldCost ri (d + 1)
    let edges := bgsSavedEdge h seed tree ri ow leaf children e
    let mp := edgeMaskPos ri e edges (d + 1) (s.getMem 0x2408, pos)
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧ t.pc = 0x18e0 ∧
      t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧ t.getReg .x18 = BitVec.ofNat 64 ow ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      MemNode129 t 0x4000 (Spec.bgsOwnerNodeF h seed tree ri ow children 0 0) ∧
      (ow = target → (∀ j ≤ d, MemNode t (bgsEdgeDst sig ri j) (node129To128 (edges j))) ∧
        MemWord t 0x2408 mp.1 ∧ MemWord t 0x24c8 (BitVec.ofNat 64 mp.2)) ∧
      Frame s t (depthFoldWrites ow target sig ri d) := by
  have hD := bgsDepth_le ri
  have weakenDepth (d : Nat) (a : Nat) (hw : depthWrites ow target sig ri d a) : depthFoldWrites ow target sig ri d a := by
    rcases hw with hw | hw | ⟨hw, hw'⟩
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · refine Or.inr (Or.inr ⟨hw, ?_⟩)
      unfold guardWrites bgsEdgeDst at *
      omega
  intro d
  induction d with
  | zero =>
    intro hd pos hposBound s hs hm hpos hrow
    obtain ⟨t, c, ht, hc, hp, htree, hri, how, hi, ho', hn, hsave, hf⟩ :=
      bgsDepth_steps h s tree ri ow target leaf sig pos ⟨0, hd.trans_le hD⟩ e seed children hs hm hrow
        hpos (by omega) hr ho htarget hd hl (he _ hd) ha hb
    refine ⟨t, c, ht, ?_, hp, htree, hri, how, hi, ho', hn 0 (by decide : 0 < 2 ^ 0), ?_, hf.weaken (weakenDepth 0)⟩
    · simpa only [bgsFoldCost, Cost.add, Nat.add_zero] using hc
    · intro hown
      have hh := hsave hown
      exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hh.node, hh.top, hh.posMem⟩
  | succ d ih =>
    intro hd pos hposBound s hs hm hpos hrow
    obtain ⟨u, ca, hu, hca, hp, _, _, _, _, _, hnodes, hsave, hf⟩ :=
      bgsDepth_steps h s tree ri ow target leaf sig pos ⟨d + 1, hd.trans_le hD⟩ e seed children hs hm hrow
        hpos (by omega) hr ho htarget hd hl (he _ hd) ha hb
    have huState : BgsDepthState tree ri ow d u := by
      simpa only [Fin.val_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using hp
    dsimp only [Fin.val_mk] at hf hsave hnodes
    have hds := hd.le
    have huMeta := hm.preserved hf
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (fun a ha hb => by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
    have huRows : NodeRow129 u 0x4000 (2 * 2 ^ d) (Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1)) := by
      intro j hj; apply hnodes j; rw [pow_succ, Nat.mul_comm]; exact hj
    let wide := decide ((Spec.bgsCAt ri (d + 1) - e (d + 1)) % 2 = 1)
    let pos' := nextWidePos pos wide
    have hpos'Bound : pos' + (d + 1) ≤ 64 := by unfold pos' nextWidePos; split_ifs <;> omega
    have hposU : ow = target → MemWord u 0x24c8 (BitVec.ofNat 64 pos') := fun hown => (hsave hown).posMem
    obtain ⟨t, cb, ht, hcb, hpc, htree, hri, how, hi, ho', hn, hsaved, hft⟩ :=
      ih (by omega) pos' hpos'Bound u huState huMeta hposU huRows
    refine ⟨t, _, hu.trans ht, hca.add hcb, hpc, htree, hri, how, hi, ho', hn, ?_, ?_⟩
    · intro hown
      have hcur := hsave hown
      have hrest := hsaved hown
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        by_cases he' : j = d + 1
        · subst j
          have hAddr : bgsEdgeDst sig ri (d + 1) + 8 < 2 ^ 64 :=
            (show bgsEdgeDst sig ri (d + 1) + 8 < 0x1000 by unfold bgsEdgeDst; omega).trans (by decide)
          exact hft.node hAddr (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega)
            (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega) hcur.node
        · exact hrest.1 j (by omega)
      · have htop : u.getMem 0x2408 = _ := hcur.top
        rw [edgeMaskPos]
        exact htop ▸ hrest.2.1
      · have htop : u.getMem 0x2408 = _ := hcur.top
        rw [edgeMaskPos]
        exact htop ▸ hrest.2.2
    · apply (hf.weaken (weakenDepth (d + 1))).trans (hft.weaken ?_)
      intro a hw
      rcases hw with hw | hw | ⟨hw, hw'⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨hw, by unfold bgsEdgeDst at *; omega⟩)

/-! ### Complete Owner Step (`0x1478..0x1914`) -/

shrincs_block bgsOwnersInit := pathRun {} Images.signImage 0x1478 2 0x1474 SymState.init
shrincs_block bgsOwnerBranch := symRunAux {} (signSlice 0x1478 3) 0x1478 3 SymState.init
shrincs_block bgsOwnerLeafInit := pathRun {} Images.signImage 0x1488 2 0x1484 SymState.init
shrincs_block bgsOwnerStore := pathRun {} Images.signImage 0x1478 14 0x18e0 SymState.init

structure BgsOwnerInput (h : Hash) (tree : Word) (ri ow count target leaf sig : Nat) (e : Nat → Nat)
    (seed : Node) (s : MachineState) : Prop where
  pc : s.pc = 0x1478
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  ownerCount : MemWord s 0x2470 (BitVec.ofNat 64 count)
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 (2 ^ Spec.bgsDepth ri))
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 (Spec.bgsCAt ri (Spec.bgsDepth ri)))
  metadata : BgsOwnerMeta ri target leaf sig e s
  seedMem : MemNode s 0 seed
  childRow : NodeRow129 s 0x3000 (2 ^ Spec.bgsDepth ri) (Spec.bgsNextRootsF h seed tree ri)

theorem bgsOwnerBranch_pc (s : MachineState) (ow count : Nat)
    (ho : s.getReg .x18 = BitVec.ofNat 64 ow) (hc : MemWord s 0x2470 (BitVec.ofNat 64 count))
    (hob : ow ≤ count) (hcb : count ≤ 64) :
    (bgsOwnerBranch.res.toState s).pc = if ow < count then 0x1484 else 0x1914 := by
  change (if !BitVec.ult (s.getReg .x18) (s.getMem 0x2470) then (0x1914 : Word) else 0x1484) = _
  have hb : count < 2 ^ 64 := hcb.trans_lt (by decide)
  rw [ho, show s.getMem 0x2470 = _ from hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hob.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsOwnerStore_mem (s : MachineState) (ow : Nat) (root : Node129)
    (hi : s.getReg .x18 = BitVec.ofNat 64 ow) (hb : ow < 64) (hr : MemNode129 s 0x4000 root) :
    let dst := 0x3800 + 32 * ow
    let t := bgsOwnerStore.res.toState s
    bgsOwnerStore.res.obligs s ∧ MemNode129 t dst root ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x3800 + 32 * ow
  have ha (off : Nat) : (s.getReg .x18 <<< 5) + BitVec.ofNat 64 (0x3800 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hi, word_shiftNat, word_addNat]; congr 1; dsimp [dst]; omega
  have h0 : (s.getReg .x18 <<< 5) + 0x3800 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x18 <<< 5) + 0x3808 = BitVec.ofNat 64 (dst + 8) := ha 8
  have h16 : (s.getReg .x18 <<< 5) + 0x3810 = BitVec.ofNat 64 (dst + 16) := ha 16
  have hlim : dst + 24 ≤ 0x4000 := by unfold dst; omega
  constructor
  · change accessValid ((s.getReg .x18 <<< 5) + 0x3810) 8 = true ∧
      accessValid ((s.getReg .x18 <<< 5) + 0x3808) 8 = true ∧ accessValid ((s.getReg .x18 <<< 5) + 0x3800) 8 = true
    rw [h16, h8, h0]
    have hmod : dst % 8 = 0 := by unfold dst; omega
    exact ⟨word_access (hlim.trans (by decide)) (by omega),
      word_access ((show dst + 16 ≤ 0x4000 by omega).trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x4000 by omega).trans (by decide)) hmod⟩
  · apply nodeStore129 ((show dst + 16 < 0x4000 by omega).trans (by decide))
    intro a
    change (if a = (s.getReg .x18 <<< 5) + 0x3810 then s.getMem 0x4010
      else if a = (s.getReg .x18 <<< 5) + 0x3808 then s.getMem 0x4008
      else if a = (s.getReg .x18 <<< 5) + 0x3800 then s.getMem 0x4000 else s.getMem a) = _
    rw [h16, h8, h0, show s.getMem 0x4000 = _ from hr.1, show s.getMem 0x4008 = _ from hr.2.1,
      show s.getMem 0x4010 = _ from hr.2.2]

def bgsOwnerWrites (ri sig ow target a : Nat) : Prop :=
  bgsPrfScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨
    (ow = target ∧ (a = 0x2408 ∨ a = 0x24c8 ∨ sig ≤ a ∧ a < sig + 16 * (Spec.bgsDepth ri + 1))) ∨
    a = 0x3800 + 32 * ow ∨ a = 0x3800 + 32 * ow + 8 ∨ a = 0x3800 + 32 * ow + 16

def bgsOwnerCost (ri : Nat) : Cost :=
  let m := 2 ^ (Spec.bgsDepth ri - 1)
  let limit := Spec.bgsCAt ri (Spec.bgsDepth ri)
  let f := bgsFoldCost ri (Spec.bgsDepth ri)
  let hashes := (2 * limit + 3) * m
  ⟨(179 + 90 * limit) * m + 22 + f.steps,
    (566 + 348 * limit) * m + 22 + f.cycles, hashes + f.blocks, hashes + f.calls⟩

def bgsSavedGuard (h : Hash) (seed : Node) (tree : Word) (ri ow leaf : Nat) (e : Nat → Nat) : Node129 :=
  Spec.bgsGuardChainF h ri ow leaf tree (Spec.bgsSkLeafF h seed tree ri ow leaf) 0
    (Spec.bgsCAt ri (Spec.bgsDepth ri) - e (Spec.bgsDepth ri))

def ownerMaskPos (ri : Nat) (e : Nat → Nat) (g : Node129) (edges : Nat → Node129) (acc : Word) (pos : Nat) : Word × Nat :=
  let gWide := decide ((Spec.bgsCAt ri (Spec.bgsDepth ri) - e (Spec.bgsDepth ri)) % 2 = 1)
  edgeMaskPos ri e edges (Spec.bgsDepth ri) (writeWideBit acc pos gWide g, nextWidePos pos gWide)

structure BgsOwnerSaved (s : MachineState) (sig ri : Nat) (e : Nat → Nat) (acc : Word) (pos : Nat)
    (g : Node129) (edges : Nat → Node129) : Prop where
  guard : MemNode s sig (node129To128 g)
  edge : ∀ j < Spec.bgsDepth ri, MemNode s (bgsEdgeDst sig ri j) (node129To128 (edges j))
  top : MemWord s 0x2408 (ownerMaskPos ri e g edges acc pos).1

/-- Build and store one owner root, saving the signature nodes and wide bits for the selected owner. -/
theorem bgsOwner_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow count target leaf sig pos : Nat) (e : Nat → Nat) (seed : Node)
    (hs : BgsOwnerInput h tree ri ow count target leaf sig e seed s)
    (hpos : ow = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposBound : pos + 7 ≤ 64)
    (hr : ri < 8) (ho : ow < count) (hcount : count ≤ 64) (htarget : target < 64)
    (hl : leaf < 2 ^ Spec.bgsDepth ri) (he : ∀ j ≤ Spec.bgsDepth ri, e j ≤ Spec.bgsCAt ri j)
    (ha : sig % 8 = 0) (hmin : 16 ≤ sig) (hb : sig + 112 ≤ 0x1000) :
    let cost := bgsOwnerCost ri
    let g := bgsSavedGuard h seed tree ri ow leaf e
    let edges := bgsSavedEdge h seed tree ri ow leaf (Spec.bgsNextRootsF h seed tree ri) e
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧
      BgsOwnerInput h tree ri (ow + 1) count target leaf sig e seed t ∧
      MemNode129 t (0x3800 + 32 * ow) (Spec.bgsRoundRootF h seed tree ri ow) ∧
      (ow = target → BgsOwnerSaved t sig ri e (s.getMem 0x2408) pos g edges) ∧
      Frame s t (bgsOwnerWrites ri sig ow target) := by
  let child := Spec.bgsNextRootsF h seed tree ri
  let a := bgsOwnerBranch.res.toState s
  let u := bgsOwnerLeafInit.res.toState a
  let d := Spec.bgsDepth ri - 1
  have hd := bgsDepth_pos ri
  have hD := bgsDepth_le ri
  have hadd : d + 1 = Spec.bgsDepth ri := Nat.sub_add_cancel hd
  have hapc := (bgsOwnerBranch_pc s ow count hs.ownerReg hs.ownerCount ho.le hcount).trans (if_pos ho)
  have haSeg := Segment.ordinary h (signBlockSteps bgsOwnerBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hsu : Segment h s u ⟨4, 4, 0, 0⟩ := haSeg.trans (Segment.ordinary h (blockSteps bgsOwnerLeafInit hapc trivial))
  have hm : BgsLeafMeta target leaf (Spec.bgsCAt ri (Spec.bgsDepth ri)) (e (Spec.bgsDepth ri)) sig u :=
    ⟨hs.metadata.targetMem, hs.metadata.leafMem, hs.guardLimit,
      by
        have hmem := hs.metadata.exponents (Spec.bgsDepth ri) le_rfl
        rw [bgsExponentAddr, if_pos rfl] at hmem; exact hmem, hs.metadata.sigMem⟩
  have hready : BgsOwnerLeavesReady tree ri ow 0 (2 ^ Spec.bgsDepth ri) u :=
    ⟨rfl, ⟨hs.treeReg, hs.roundReg, hs.ownerReg, rfl, hs.inputBase, hs.outputBase⟩, hs.leafCount⟩
  have hob := ho.trans_le hcount
  obtain ⟨v, cv, huv, hcv, hvpc, hvreg, hrow, hguard, hfv⟩ :=
    bgsOwnerLeaves h u tree ri ow target leaf (e (Spec.bgsDepth ri)) sig pos seed child hready hm
      ⟨hs.seedMem.1, hs.seedMem.2⟩ (fun j hj => ⟨(hs.childRow j hj).1, (hs.childRow j hj).2⟩)
      hpos (by omega) hr hob htarget hl (he _ le_rfl) ha hmin (by omega)
  let w := bgsFirstDepth.res.toState v
  have hvw : Segment h v w ⟨2, 2, 0, 0⟩ := Segment.ordinary h (blockSteps bgsFirstDepth hvpc trivial)
  have hmu : BgsOwnerMeta ri target leaf sig e u :=
    ⟨hs.metadata.targetMem, hs.metadata.leafMem, hs.metadata.sigMem, hs.metadata.maxDepth, hs.metadata.exponents⟩
  have hmv := hmu.preserved hfv
    (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
    (fun a ha hb => by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
  have hw : BgsDepthState tree ri ow d w :=
    ⟨rfl, hvreg.treeReg, hvreg.roundReg, hvreg.ownerReg, hmv.maxDepth, hvreg.inputBase, hvreg.outputBase⟩
  have hwrow : NodeRow129 w 0x4000 (2 * 2 ^ d) (Spec.bgsOwnerNodeF h seed tree ri ow child (d + 1)) := by
    have hp : 2 * 2 ^ d = 2 ^ Spec.bgsDepth ri := by rw [← hadd, pow_succ, Nat.mul_comm]
    rw [hp, hadd]; intro j hj; exact ⟨(hrow j hj).1, (hrow j hj).2⟩
  let gWide := decide ((Spec.bgsCAt ri (Spec.bgsDepth ri) - e (Spec.bgsDepth ri)) % 2 = 1)
  let pos1 := nextWidePos pos gWide
  have hpos1Bound : pos1 + (d + 1) ≤ 64 := by unfold pos1 nextWidePos; split_ifs <;> omega
  have hposW : ow = target → MemWord w 0x24c8 (BitVec.ofNat 64 pos1) := fun hsel => (hguard hsel).posMem
  obtain ⟨x, cx, hwx, hcx, hxpc, htree, hri, how, hi, ho', hroot, hedges, hfx⟩ :=
    bgsDepthFold h tree ri ow target leaf sig e seed child hr hob htarget hl (fun j hj => he j hj.le) ha hb
      d (by omega) pos1 hpos1Bound w hw ⟨hmv.targetMem, hmv.leafMem, hmv.sigMem, hmv.maxDepth, hmv.exponents⟩ hposW hwrow
  let t := bgsOwnerStore.res.toState x
  have hroot' : MemNode129 x 0x4000 (Spec.bgsRoundRootF h seed tree ri ow) := by rw [Spec.bgsRoundRootF_eq]; exact hroot
  obtain ⟨hobl, hstore, hft⟩ := bgsOwnerStore_mem x ow _ how hob hroot'
  have hxt : Segment h x t ⟨13, 13, 0, 0⟩ := Segment.ordinary h (blockSteps bgsOwnerStore hxpc hobl)
  have hf : Frame s t (bgsOwnerWrites ri sig ow target) := by
    apply ((hfv.weaken ?_).trans (hfx.weaken ?_)).trans (hft.weaken ?_)
    · intro a ha'; unfold bgsLeavesWrites guardWrites bgsOwnerWrites at *; omega
    · intro a ha'; unfold depthFoldWrites bgsOwnerWrites bgsPrfScratch bgsEdgeDst at *; omega
    · exact fun _ ha' => Or.inr (Or.inr (Or.inr ha'))
  have hmFinal := hs.metadata.preserved hf
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
    (fun a ha hb => by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
  have howner : t.getReg .x18 = BitVec.ofNat 64 (ow + 1) := by
    change x.getReg .x18 + 1 = _; rw [how]; exact word_addNat ow 1
  have keep (a : Nat) (hb' : a < 2 ^ 64) (hn : ¬ bgsOwnerWrites ri sig ow target a) (z : Word)
      (hm : MemWord s a z) : MemWord t a z := (hf _ hb' hn).trans hm
  have hk : MemNode t 0 seed := hf.node (by decide)
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
    (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega) hs.seedMem
  refine ⟨t, _, (((hsu.trans huv).trans hvw).trans hwx).trans hxt, ?_,
    ⟨rfl, htree, hri, howner, hi, ho',
      keep _ (by decide) (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega) _ hs.ownerCount,
      keep _ (by decide) (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega) _ hs.leafCount,
      keep _ (by decide) (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega) _ hs.guardLimit, hmFinal, hk, ?_⟩,
    hstore, ?_, hf⟩
  · rw [hadd] at hcx
    obtain ⟨h0, h1, h2, h3⟩ := hcv
    obtain ⟨h4, h5, h6, h7⟩ := hcx
    exact ⟨by dsimp only [bgsOwnerCost, Cost.add] at *; omega,
      by dsimp only [bgsOwnerCost, Cost.add] at *; omega,
      by simp only [Cost.add, bgsOwnerCost, Nat.zero_add, Nat.add_zero, h2, h6],
      by simp only [Cost.add, bgsOwnerCost, Nat.zero_add, Nat.add_zero, h3, h7]⟩
  · intro j hj
    have hn' : 2 ^ Spec.bgsDepth ri ≤ 64 := Nat.pow_le_pow_right (by decide) hD
    have hj' : 0x3000 + 32 * j + 16 < 0x3800 := by omega
    exact hf.node129 (hj'.trans (by decide))
      (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
      (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega)
      (by unfold bgsOwnerWrites bgsPrfScratch guardScratch; omega) (hs.childRow j hj)
  · intro hsel
    have hg := hguard hsel
    have hs' := hedges hsel
    have hda : sig + 8 < 2 ^ 64 := (show sig + 8 < 0x1000 by omega).trans (by decide)
    refine ⟨hft.node hda (by omega) (by omega) (hfx.node hda
      (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega)
      (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega) hg.node), ?_, ?_⟩
    · intro j hj
      have hdst : bgsEdgeDst sig ri j + 8 < 0x1000 := by unfold bgsEdgeDst; omega
      exact hft.node (hdst.trans (by decide)) (by omega) (by omega) (hs'.1 _ (by omega))
    · have hM : w.getMem 0x2408 = writeWideBit (s.getMem 0x2408) pos gWide (bgsSavedGuard h seed tree ri ow leaf e) := hg.top
      have hh := (hft 0x2408 (by decide) (by omega)).trans hs'.2.1
      unfold ownerMaskPos
      rwa [hadd, hM] at hh

end ShrincsGolfCandidate.V3.SignBgsRefinement
