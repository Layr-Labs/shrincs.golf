import ShrincsGolfCandidate.V3.SignHtGrind

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtXmss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon SignHtGrind
open Requests Digits BgsCode

shrincs_block xmssParentBranch := symRunAux {} (signSlice 0x1fa8 1) 0x1fa8 1 SymState.init
shrincs_block xmssParentRequest := pathRun {noAlias := true} Images.signImage 0 28 0x1fac hashBases
shrincs_block xmssParentStore := pathRun {} Images.signImage 0x1fa8 10 0x2018 hashBases

structure XmssParentReady (l : Fin 4) (tree : Word) (height p count : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1fa8
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  parent : s.getReg .x23 = BitVec.ofNat 64 p
  countReg : s.getReg .x24 = BitVec.ofNat 64 count
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def xmssHeader (l h p : Word) : Word :=
  32 ||| (l <<< 8) ||| (h <<< 12) ||| (p <<< 16)

private theorem xmssHeader_eq (l height p : Nat) (hl : l < 4) (hh : height < 16) (hp : p < 512) :
    xmssHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 height) (BitVec.ofNat 64 p) = w0XmssNode l height p := by
  have ha : 32 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 32 + l * 2 ^ 8 + height * 2 ^ 12 < 2 ^ 16 := by omega
  have hc : 32 + l * 2 ^ 8 + height * 2 ^ 12 + p * 2 ^ 16 < 2 ^ 28 := by omega
  change (((BitVec.ofNat 64 32 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 height <<< 12)) |||
    (BitVec.ofNat 64 p <<< 16)) = _
  rw [word_or_shift 32 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ height 12 ha (hb.trans (by decide)),
    word_or_shift _ p 16 hb (hc.trans (by decide))]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt (hp.trans (by decide : 512 < 4096))]
  simp only [Nat.mul_comm l, Nat.mul_comm height, Nat.mul_comm p]

private theorem xmssAddress (s : MachineState) (p shift off : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) :
    (s.getReg .x23 <<< shift) + BitVec.ofNat 64 (0x5000 + off) =
      BitVec.ofNat 64 (0x5000 + p * 2 ^ shift + off) := by
  rw [hp, word_shiftNat, word_addNat]
  congr 1
  omega

private theorem xmssRequest_obligs {s : MachineState} {p : Nat}
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hsmall : p < 512) :
    xmssParentRequest.res.obligs s := by
  have valid (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) 8 = true := by
    rw [xmssAddress s p 5 o hp]
    apply word_access
    · change 0x5000 + p * 32 + o + 8 ≤ 16777216
      omega
    · omega
  have separate (o low : Nat) (ho : o ≤ 24) (hlow : low < 0x5000) :
      ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [xmssAddress s p 5 o hp]
    have hb : 0x5000 + p * 2 ^ 5 + o < 0x9000 := by omega
    exact word_neNat (hb.trans (by decide)) (hlow.trans (by decide)) (by omega)
  simp only [xmssParentRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact separate 24 0x2000 (by decide) (by decide)
  · exact separate 24 0x2008 (by decide) (by decide)
  · exact separate 24 0x2010 (by decide) (by decide)
  · exact separate 24 0x2018 (by decide) (by decide)
  · exact separate 24 0x2020 (by decide) (by decide)
  · exact valid 24 (by decide) (by decide)
  · exact separate 16 0x2000 (by decide) (by decide)
  · exact separate 16 0x2008 (by decide) (by decide)
  · exact separate 16 0x2010 (by decide) (by decide)
  · exact separate 16 0x2018 (by decide) (by decide)
  · exact valid 16 (by decide) (by decide)
  · exact separate 8 0x2000 (by decide) (by decide)
  · exact separate 8 0x2008 (by decide) (by decide)
  · exact separate 8 0x2010 (by decide) (by decide)
  · exact valid 8 (by decide) (by decide)
  · exact separate 0 0x2000 (by decide) (by decide)
  · exact separate 0 0x2008 (by decide) (by decide)
  · exact valid 0 (by decide) (by decide)

private theorem xmssRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (xmssParentRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x23 <<< 5
      ![xmssHeader (s.getReg .x8) (s.getReg .x22) (s.getReg .x23), s.getReg .x9,
        s.getMem (a + 0x5000), s.getMem (a + 0x5008), s.getMem (a + 0x5010),
        s.getMem (a + 0x5018), 0, 0] i) := by
  fin_cases i <;> rfl

private theorem xmssRequest_hash (h : Hash) (l : Fin 4) (tree : Word) (height p : Nat)
    (s : MachineState) (left right : Node)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val) (ht : s.getReg .x9 = tree)
    (hh : s.getReg .x22 = BitVec.ofNat 64 height) (hp : s.getReg .x23 = BitVec.ofNat 64 p)
    (hheight : height < 16) (hsmall : p < 512)
    (hm₀ : MemNode s (0x5000 + 16 * (2 * p)) left)
    (hm₁ : MemNode s (0x5000 + 16 * (2 * p + 1)) right) :
    let pre := xmssParentRequest.res.toState s
    let query := reqXmssNode l.val height p tree left right
    Segment h pre (writeHash pre (h query)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall xmssParentRequest s (xmssRequest_obligs hp hsmall) rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hu := xmssRequest_words s i
    have hword (o : Nat) : (s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o) =
        BitVec.ofNat 64 (0x5000 + 32 * p + o) := by
      simpa only [Nat.reducePow, Nat.mul_comm 32 p] using xmssAddress s p 5 o hp
    have he0 : s.getMem ((s.getReg .x23 <<< 5) + 0x5000) = left.1 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 0)) = _
      rw [hword 0, Nat.add_zero, show 32 * p = 16 * (2 * p) by omega]
      exact hm₀.1
    have he1 : s.getMem ((s.getReg .x23 <<< 5) + 0x5008) = left.2 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 8)) = _
      rw [hword 8, show 32 * p = 16 * (2 * p) by omega]
      exact hm₀.2
    have he2 : s.getMem ((s.getReg .x23 <<< 5) + 0x5010) = right.1 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 16)) = _
      rw [hword 16, show 0x5000 + 32 * p + 16 = 0x5000 + 16 * (2 * p + 1) by omega]
      exact hm₁.1
    have he3 : s.getMem ((s.getReg .x23 <<< 5) + 0x5018) = right.2 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 24)) = _
      rw [hword 24, show 0x5000 + 32 * p + 24 = 0x5000 + 16 * (2 * p + 1) + 8 by omega]
      exact hm₁.2
    dsimp only at hu
    rw [he0, he1, he2, he3, hl, ht, hh, hp, xmssHeader_eq _ _ _ l.isLt hheight hsmall] at hu
    exact hu

private theorem xmssParentBranch_pc (s : MachineState) (p count : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hc : s.getReg .x24 = BitVec.ofNat 64 count)
    (hsmall : p ≤ count) (hcount : count ≤ 512) :
    (xmssParentBranch.res.toState s).pc = if p < count then 0x1fac else 0x203c := by
  change (if !BitVec.ult (s.getReg .x23) (s.getReg .x24) then (0x203c : Word) else 0x1fac) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem xmssParentStore_mem (s : MachineState) (p : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hsmall : p < 512) :
    let a := 0x5000 + 16 * p
    let t := xmssParentStore.res.toState s
    xmssParentStore.res.obligs s ∧
      MemNode t a (s.getMem 0x2200, s.getMem 0x2208) ∧
      Frame s t (fun b => b = a ∨ b = a + 8) := by
  let a := 0x5000 + 16 * p
  let t := xmssParentStore.res.toState s
  have ha0 : (s.getReg .x23 <<< 4) + 0x5000 = BitVec.ofNat 64 a := by
    change (s.getReg .x23 <<< 4) + BitVec.ofNat 64 (0x5000 + 0) = _
    exact (xmssAddress s p 4 0 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have ha1 : (s.getReg .x23 <<< 4) + 0x5008 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x23 <<< 4) + BitVec.ofNat 64 (0x5000 + 8) = _
    exact (xmssAddress s p 4 8 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have hh : a + 16 < 0x9000 := by dsimp [a]; omega
  have ha_lt : a < 2 ^ 64 := (show a < 0x9000 by omega).trans (by decide)
  have ha1_lt : a + 8 < 2 ^ 64 := (show a + 8 < 0x9000 by omega).trans (by decide)
  have hab : a + 16 ≤ MEMORY_BYTES := hh.le.trans (by decide)
  have ha8 : a % 8 = 0 := by dsimp [a]; omega
  have hdiff : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (a + 8) := word_neNat ha_lt ha1_lt (by omega)
  have hmem (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (a + 8) then s.getMem 0x2208
      else if addr = BitVec.ofNat 64 a then s.getMem 0x2200 else s.getMem addr := by
    change (if addr = (s.getReg .x23 <<< 4) + 0x5008 then s.getMem 0x2208
      else if addr = (s.getReg .x23 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem addr) = _
    rw [ha0, ha1]
  refine ⟨?_, ?_, ?_⟩
  · change accessValid ((s.getReg .x23 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x23 <<< 4) + 0x5000) 8 = true
    rw [ha0, ha1]
    exact ⟨word_access (by omega : a + 8 + 8 ≤ MEMORY_BYTES) (by omega),
      word_access (by omega : a + 8 ≤ MEMORY_BYTES) ha8⟩
  · constructor
    · change t.getMem (BitVec.ofNat 64 a) = s.getMem 0x2200
      rw [hmem, if_neg hdiff, if_pos rfl]
    · change t.getMem (BitVec.ofNat 64 (a + 8)) = s.getMem 0x2208
      rw [hmem, if_pos rfl]
  · intro b hb hnot
    rw [hmem, if_neg (word_neNat hb ha1_lt (fun he => hnot (Or.inr he))),
      if_neg (word_neNat hb ha_lt (fun he => hnot (Or.inl he)))]

private theorem xmssParentStep (h : Hash) (l : Fin 4) (tree : Word)
    (height p count : Nat) (s : MachineState)
    (hs : XmssParentReady l tree height p count s) (hheight : height < 16)
    (hp : p < count) (hc : count ≤ 512) (left right : Node)
    (hleft : MemNode s (0x5000 + 16 * (2 * p)) left)
    (hright : MemNode s (0x5000 + 16 * (2 * p + 1)) right) :
    ∃ t c, Segment h s t c ∧ c.Fits 39 168 1 1 ∧ XmssParentReady l tree height (p + 1) count t ∧
      MemNode t (0x5000 + 16 * p) (loNode (h (reqXmssNode l.val height p tree left right))) ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧
      Frame s t (fun a => wotsScratch a ∨ a = 0x5000 + 16 * p ∨ a = 0x5000 + 16 * p + 8) := by
  let b := xmssParentBranch.res.toState s
  have hbranch : b.pc = 0x1fac :=
    (xmssParentBranch_pc s p count hs.parent hs.countReg hp.le hc).trans (if_pos hp)
  have h₁ := Segment.ordinary h (signBlockSteps xmssParentBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hsmall := hp.trans_le hc
  have h₂ := Segment.ordinary h (hashBasesSteps xmssParentRequest hbranch hs.inputBase hs.outputBase
    (xmssRequest_obligs hs.parent hsmall))
  have h₃ := xmssRequest_hash h l tree height p b left right hs.layer hs.treeReg hs.heightReg hs.parent
    hheight hsmall ⟨hleft.1, hleft.2⟩ ⟨hright.1, hright.2⟩
  let pre := xmssParentRequest.res.toState b
  let ans := h (reqXmssNode l.val height p tree left right)
  let post := writeHash pre ans
  let t := xmssParentStore.res.toState post
  have hp' : post.getReg .x23 = BitVec.ofNat 64 p := hs.parent
  obtain ⟨hobl, hstore, hframe⟩ := xmssParentStore_mem post p hp' hsmall
  have h₄ := Segment.ordinary h (hashBasesSteps xmssParentStore (s := post) (by rfl) (by rfl) (by rfl) hobl)
  have hseg := ((h₁.trans h₂).trans h₃).trans h₄
  have hn : MemNode t (0x5000 + 16 * p) (loNode ans) := ⟨hstore.1, hstore.2⟩
  have hfb : Frame s b wotsScratch := Frame.refl _ _
  have hpre := scratchFrame b (r := xmssParentRequest.res) (by decide +kernel)
  have hpost : Frame pre post wotsScratch := by
    apply Frame.of_hash
    intro i
    change wotsScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  have hf : Frame s post (fun a =>
      wotsScratch a ∨ a = 0x5000 + 16 * p ∨ a = 0x5000 + 16 * p + 8) :=
    ((hfb.trans hpre).trans hpost).weaken (fun _ hw => Or.inl hw)
  refine ⟨t, _, hseg, by decide, ⟨rfl, hs.layer, hs.treeReg, hs.heightReg, ?_, hs.countReg, rfl, rfl⟩,
    hn, rfl, rfl, rfl, hf.trans (hframe.weaken (fun _ hw => Or.inr hw))⟩
  change post.getReg .x23 + 1 = _
  rw [hp']
  exact word_addNat p 1

structure XmssRowEnd (l : Fin 4) (tree : Word) (height count : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x203c
  layer : t.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : t.getReg .x9 = tree
  heightReg : t.getReg .x22 = BitVec.ofNat 64 height
  countReg : t.getReg .x24 = BitVec.ofNat 64 count
  inputBase : t.getReg .x31 = 0x2000
  outputBase : t.getReg .x3 = 0x2200
  target : t.getReg .x20 = s.getReg .x20
  sigPtr : t.getReg .x21 = s.getReg .x21
  active : t.getReg .x19 = s.getReg .x19
  outside : Frame s t (fun a =>
    ((0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d0)) ∨
    (0x5000 ≤ a ∧ a < 0x5000 + 16 * count))

/-- Merge a complete row of XMSS children in place, one hash per parent. -/
theorem xmssMergeRow (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height count : Nat) (s : MachineState) (hh : height < 15) (hc : count ≤ 512)
    (hs : XmssParentReady l tree (height + 1) 0 count s)
    (hactive : 2 * count ≤ Spec.xmssLevelCount (htN l) height)
    (hm : NodeRow s 0x5000 (2 * count) (Spec.xmssNodeF h seed l tree height)) :
    ∃ t c, Segment h s t c ∧ c.Fits (39 * count + 1) (168 * count + 1) count count ∧
      XmssRowEnd l tree (height + 1) count s t ∧
      NodeRow t 0x5000 count (Spec.xmssNodeF h seed l tree (height + 1)) := by
  let children := Spec.xmssNodeF h seed l tree height
  let parents := Spec.xmssNodeF h seed l tree (height + 1)
  let written := fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x5000 + 16 * count)
  let inv := fun p t => XmssParentReady l tree (height + 1) p count t ∧
    FoldRow t 0x5000 count p children parents ∧
    t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧ Frame s t written
  have advance (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 39 168 1 1 ∧ inv (i + 1) u := by
    obtain ⟨hl, hr⟩ := ht.2.1.children hi
    obtain ⟨u, c, hu, hcost, hready, hnode, hx20, hx21, hx19, hf⟩ :=
      xmssParentStep h l tree (height + 1) i count t ht.1 (by omega) hi hc _ _ hl hr
    have hlim : 0x5000 + 32 * count < 2 ^ 64 :=
      (show 0x5000 + 32 * count ≤ 0x9000 by omega).trans_lt (by decide)
    have hdisj : ∀ a, 0x5000 ≤ a → a < 0x5000 + 32 * count → ¬ wotsScratch a := by
      intro a ha _ h
      rcases h with h | h <;> omega
    have hw : Frame t u written := by
      apply hf.weaken
      intro a ha
      rcases ha with ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hnode' : MemNode u (0x5000 + 16 * i) (parents i) := by
      change MemNode u _ (Spec.xmssNodeF h seed l tree (height + 1) i)
      rw [Spec.xmssNodeF, if_pos (show 2 * i + 1 < Spec.xmssLevelCount (htN l) height by omega)]
      exact hnode
    exact ⟨u, c, hu, hcost, hready, ht.2.1.next hi hlim hdisj hnode' hf,
      hx20.trans ht.2.2.1, hx21.trans ht.2.2.2.1, hx19.trans ht.2.2.2.2.1, ht.2.2.2.2.2.trans hw⟩
  have hinit : inv 0 s := ⟨hs, by intro i hi; simpa using hm i hi, rfl, rfl, rfl, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hcost, hend⟩ := countedLoop h inv 39 168 1 1 advance s hinit
  let u := xmssParentBranch.res.toState t
  have hp : u.pc = 0x203c :=
    (xmssParentBranch_pc t count count hend.1.parent hend.1.countReg le_rfl hc).trans (if_neg (by omega))
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h
    (signBlockSteps xmssParentBranch (s := t) (signSlice_code (by decide) (by decide) (by decide))
      (hend.1.pc ▸ SymState.init_toState t) trivial)
  have hcost' := Cost.Fits.add hcost (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide)
  have hm' := hend.2.1.finish
  exact ⟨u, _, ht.trans hu, by simpa only [Nat.one_mul, Nat.add_zero] using hcost',
    ⟨hp, hend.1.layer, hend.1.treeReg, hend.1.heightReg, hend.1.countReg,
      hend.1.inputBase, hend.1.outputBase, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2⟩,
    fun i hi => ⟨(hm' i hi).1, (hm' i hi).2⟩⟩

shrincs_block xmssOddBranch := symRunAux {} (signSlice 0x203c 2) 0x203c 2 SymState.init
shrincs_block xmssPromote := pathRun {} Images.signImage 0x206c 11 0x2044 SymState.init
shrincs_block xmssAdvance := pathRun {} Images.signImage 0x1f60 5 0x206c SymState.init
shrincs_block xmssFinish := pathRun {} Images.signImage 0x1a64 10 0x207c SymState.init

private theorem xmssOddBranch_pc (s : MachineState) (n : Nat)
    (hn : n ≤ 1024) (hcount : s.getReg .x19 = BitVec.ofNat 64 n) :
    (xmssOddBranch.res.toState s).pc = if n % 2 = 0 then 0x206c else 0x2044 := by
  change (if (s.getReg .x19 &&& 1#64) == 0#64 then (0x206c : Word) else 0x2044) = _
  have hm := htLeafWord n (hn.trans_lt (by decide)) 1 (by decide)
  have he : BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 := by decide
  rw [he] at hm
  rw [hcount, hm]
  by_cases hn' : n % 2 = 0
  · simp [hn']
  · have hb : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne := word_neNat (hb.trans (by decide)) (by decide) hn'
    simp [hn', hne]

private theorem xmssPred_word (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n - 1) := by
  conv_lhs => rw [show n = n - 1 + 1 by omega, ← word_addNat, add_assoc,
    show (1#64 + (-1 : Word)) = (0 : Word) by decide, add_zero]

private theorem xmssPromote_steps (s : MachineState) (n : Nat) (node : Node)
    (hp : s.pc = 0x2044) (hn : 1 < n) (hb : n ≤ 1024)
    (hcount : s.getReg .x19 = BitVec.ofNat 64 n)
    (hpairs : s.getReg .x24 = BitVec.ofNat 64 (n / 2))
    (hnode : MemNode s (0x5000 + 16 * (n - 1)) node) :
    let t := xmssPromote.res.toState s
    Steps Images.signImage s 10 10 t ∧ t.pc = 0x206c ∧
      MemNode t (0x5000 + 16 * (n / 2)) node ∧
      Frame s t (fun a => a = 0x5000 + 16 * (n / 2) ∨ a = 0x5000 + 16 * (n / 2) + 8) := by
  let src := 0x5000 + 16 * (n - 1)
  let dst := 0x5000 + 16 * (n / 2)
  let hs := xmssPromote.res.toState s
  have ha (off : Nat) :
      ((s.getReg .x19 + (-1 : Word)) <<< 4) + BitVec.ofNat 64 (0x5000 + off) =
        BitVec.ofNat 64 (src + off) := by
    rw [hcount, xmssPred_word _ (by omega), word_shiftNat, word_addNat]
    congr 1
    dsimp [src]
    omega
  have hd (off : Nat) :
      (s.getReg .x24 <<< 4) + BitVec.ofNat 64 (0x5000 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hpairs, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have validSrc (off : Nat) (ho : off ≤ 8) (ha : off % 8 = 0) : accessValid (BitVec.ofNat 64 (src + off)) 8 = true := by
    apply word_access
    · unfold MEMORY_BYTES; dsimp [src]; omega
    · dsimp [src]; omega
  have validDst (off : Nat) (ho : off ≤ 8) (ha : off % 8 = 0) : accessValid (BitVec.ofNat 64 (dst + off)) 8 = true := by
    apply word_access
    · unfold MEMORY_BYTES; dsimp [dst]; omega
    · dsimp [dst]; omega
  have h0 := ha 0
  have h8 := ha 8
  have hd0 := hd 0
  have hd8 := hd 8
  simp only [Nat.add_zero] at h0 hd0
  have hobl : xmssPromote.res.obligs s := by
    change accessValid ((s.getReg .x24 <<< 4) + 0x5008#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 4) + 0x5000#64) 8 = true ∧
      accessValid (((s.getReg .x19 + -1) <<< 4) + 0x5008#64) 8 = true ∧
      accessValid (((s.getReg .x19 + -1) <<< 4) + 0x5000#64) 8 = true
    rw [hd8, hd0, h8, h0]
    exact ⟨validDst 8 (by decide) (by decide), validDst 0 (by decide) (by decide),
      validSrc 8 (by decide) (by decide), validSrc 0 (by decide) (by decide)⟩
  have hmem (a : Word) : hs.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then node.2
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = (s.getReg .x24 <<< 4) + 0x5008#64 then
      s.getMem (((s.getReg .x19 + -1) <<< 4) + 0x5008#64) else
      if a = (s.getReg .x24 <<< 4) + 0x5000#64 then
      s.getMem (((s.getReg .x19 + -1) <<< 4) + 0x5000#64) else s.getMem a) = _
    rw [hd8, hd0, h8, h0, show s.getMem (BitVec.ofNat 64 src) = _ from hnode.1,
      show s.getMem (BitVec.ofNat 64 (src + 8)) = _ from hnode.2]
  have hlt : dst + 8 < 0x9000 := by dsimp [dst]; omega
  exact ⟨blockSteps xmssPromote hp hobl, rfl, nodeStore (hlt.trans (by decide)) hmem⟩

/-- Finish the active row, including promotion of an unpaired final child. -/
theorem xmssPromoteOdd (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height n : Nat) (s t : MachineState)
    (hn : n = Spec.xmssLevelCount (htN l) height) (hb : n ≤ 1024) (hpos : 1 < n)
    (hr : XmssRowEnd l tree (height + 1) (n / 2) s t)
    (hs : s.getReg .x19 = BitVec.ofNat 64 n)
    (children : NodeRow s 0x5000 n (Spec.xmssNodeF h seed l tree height))
    (parents : NodeRow t 0x5000 (n / 2) (Spec.xmssNodeF h seed l tree (height + 1))) :
    ∃ u c, Segment h t u c ∧ c.Fits 12 12 0 0 ∧ u.pc = 0x206c ∧
      u.getReg .x8 = BitVec.ofNat 64 l.val ∧ u.getReg .x9 = tree ∧
      u.getReg .x19 = BitVec.ofNat 64 n ∧ u.getReg .x22 = BitVec.ofNat 64 (height + 1) ∧
      u.getReg .x20 = t.getReg .x20 ∧ u.getReg .x21 = t.getReg .x21 ∧
      u.getReg .x31 = 0x2000 ∧ u.getReg .x3 = 0x2200 ∧
      NodeRow u 0x5000 ((n + 1) / 2) (Spec.xmssNodeF h seed l tree (height + 1)) ∧
      Frame t u (fun a => a = 0x5000 + 16 * (n / 2) ∨ a = 0x5000 + 16 * (n / 2) + 8) := by
  let v := xmssOddBranch.res.toState t
  have hbStep := signBlockSteps xmssOddBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hr.pc ▸ SymState.init_toState t) trivial
  have hc : t.getReg .x19 = BitVec.ofNat 64 n := hr.active.trans hs
  have hpc := xmssOddBranch_pc t n hb hc
  by_cases he : n % 2 = 0
  · have hrow : (n + 1) / 2 = n / 2 := by omega
    refine ⟨v, _, Segment.ordinary h hbStep, by decide, hpc.trans (if_pos he), hr.layer,
      hr.treeReg, hc, hr.heightReg, rfl, rfl, hr.inputBase, hr.outputBase, ?_, Frame.refl _ _⟩
    rw [hrow]
    exact parents
  · have hlast : n - 1 = 2 * (n / 2) := by omega
    have hcNode := children (n - 1) (by omega)
    have hslot : 0x5000 + 16 * (n - 1) + 8 < 0x9000 := by omega
    have hkeep := hr.outside.node (hslot.trans (by decide)) (by omega) (by omega) hcNode
    let node := Spec.xmssNodeF h seed l tree height (n - 1)
    let u := xmssPromote.res.toState v
    obtain ⟨hstep, hpu, hw, hf⟩ :=
      xmssPromote_steps v n node (hpc.trans (if_neg he)) hpos hb hc hr.countReg hkeep
    refine ⟨u, _, Segment.ordinary h (hbStep.trans hstep), by decide, hpu, hr.layer,
      hr.treeReg, hc, hr.heightReg, rfl, rfl, hr.inputBase, hr.outputBase, ?_, hf⟩
    intro i hi
    by_cases hj : i = n / 2
    · subst i
      rw [Spec.xmssNodeF, if_neg (show ¬ 2 * (n / 2) + 1 < Spec.xmssLevelCount (htN l) height by
        rw [← hn]; omega)]
      simpa only [node, hlast] using hw
    · have hsmall : i < n / 2 := by omega
      have hlt : 0x5000 + 16 * i + 8 < 0x9000 := by omega
      exact hf.node (hlt.trans (by decide)) (by omega) (by omega) (parents i hsmall)

/-- Transfer the XMSS root to the digest input of the next layer. -/
theorem xmssFinish_steps {s : MachineState} {l : Fin 4} {root : Node}
    (hp : s.pc = 0x207c) (hl : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hr : MemNode s 0x5000 root) :
    let t := xmssFinish.res.toState s
    Steps Images.signImage s 9 9 t ∧ t.pc = 0x1a64 ∧
      MemNode t 0x2240 root ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      Frame s t (fun a => a = 0x2240 ∨ a = 0x2248 ∨ a = 0x2480) := by
  refine ⟨blockSteps xmssFinish hp trivial, rfl, ⟨hr.1, hr.2⟩, ?_,
    Frame.of_constant_writes s xmssFinish.res _ (by decide +kernel)⟩
  change s.getReg .x8 + 1 = _
  rw [hl]
  exact word_addNat l.val 1

shrincs_block xmssCapture := pathRun {noAlias := true} Images.signImage 0x1f98 9 0x1f70 SymState.init
shrincs_block xmssAuthChoice := symRunAux {} (signSlice 0x1f68 2) 0x1f68 2 SymState.init
shrincs_block xmssAuthZero := pathRun {} Images.signImage 0x1f98 3 0x1f90 SymState.init
shrincs_block xmssPairsInit := pathRun {} Images.signImage 0x1fa8 5 0x1f98 SymState.init
shrincs_block xmssLevelBranch := symRunAux {} (signSlice 0x1f60 2) 0x1f60 2 SymState.init

private theorem xmssCapture_steps (s : MachineState) (idx dst : Nat) (node : Node)
    (hp : s.pc = 0x1f70) (hi : s.getReg .x5 = BitVec.ofNat 64 idx)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (hidx : idx < 1024)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0)
    (hm : MemNode s (0x5000 + 16 * idx) node) :
    let t := xmssCapture.res.toState s
    Steps Images.signImage s 8 8 t ∧ t.pc = 0x1f98 ∧ MemNode t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let t := xmssCapture.res.toState s
  let a := 0x5000 + 16 * idx
  have haBound : a + 8 < 0x9000 := by dsimp [a]; omega
  have hdBound : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have hd0 : dst < 2 ^ 64 := (show dst ≤ dst + 8 by omega).trans_lt hdBound
  have ha0 : a < 2 ^ 64 := (show a < 0x9000 by omega).trans (by decide)
  have ha1 : a + 8 < 2 ^ 64 := haBound.trans (by decide)
  have hload0 : (s.getReg .x5 <<< 4) + 0x5000 = BitVec.ofNat 64 a := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5000 = _
    rw [hi, word_shiftNat, word_addNat]; exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hload1 : (s.getReg .x5 <<< 4) + 0x5008 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5008 = _
    rw [hi, word_shiftNat, word_addNat]; exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hdst1 : s.getReg .x21 + 8 = BitVec.ofNat 64 (dst + 8) := by rw [hd]; exact word_addNat dst 8
  have hvalidDst0 : accessValid (s.getReg .x21) 8 = true := by
    rw [hd]; exact word_access ((show dst + 8 ≤ 0xbe0 by omega).trans (by decide)) halign
  have hvalidDst1 : accessValid (s.getReg .x21 + 8) 8 = true := by
    rw [hdst1]; exact word_access (hbound.trans (by decide)) (by omega)
  have hvalidLoad0 : accessValid ((s.getReg .x5 <<< 4) + 0x5000) 8 = true := by
    rw [hload0]; exact word_access (haBound.le.trans (by decide)) (by dsimp [a]; omega)
  have hvalidLoad1 : accessValid ((s.getReg .x5 <<< 4) + 0x5008) 8 = true := by
    rw [hload1]; apply word_access
    · have h : a + 16 ≤ 0x9000 := by dsimp [a]; omega
      exact h.trans (by decide)
    · dsimp [a]; omega
  have hne : (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21 := by
    rw [hload1, hd]; exact word_neNat ha1 hd0 (by dsimp [a]; omega)
  have hdz : s.getReg .x21 + 0#64 = s.getReg .x21 := add_zero _
  have hobl : xmssCapture.res.obligs s := by
    simp only [xmssCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨hvalidDst1, ?_, hvalidLoad1, ?_, hvalidLoad0⟩
    · rw [hdz]; change (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21; exact hne
    · rw [hdz]; exact hvalidDst0
  have hword (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (dst + 8) then node.2
      else if addr = BitVec.ofNat 64 dst then node.1 else s.getMem addr := by
    change (if addr = s.getReg .x21 + 8 then s.getMem ((s.getReg .x5 <<< 4) + 0x5008)
      else if addr = s.getReg .x21 + 0#64 then s.getMem ((s.getReg .x5 <<< 4) + 0x5000)
      else s.getMem addr) = _
    rw [hdz, hdst1, hd, hload1, hload0, show s.getMem (BitVec.ofNat 64 a) = _ from hm.1,
      show s.getMem (BitVec.ofNat 64 (a + 8)) = _ from hm.2]
  refine ⟨blockSteps xmssCapture hp hobl, rfl, ?_, ?_⟩
  · constructor
    · change t.getMem (BitVec.ofNat 64 dst) = node.1
      rw [hword, if_neg (word_neNat hd0 hdBound (by omega)), if_pos rfl]
    · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2
      rw [hword, if_pos rfl]
  · intro j hj hnot
    rw [hword, if_neg (word_neNat hj hdBound (fun h => hnot (Or.inr h))),
      if_neg (word_neNat hj hd0 (fun h => hnot (Or.inl h)))]

private theorem xmssAuthChoice_pc (s : MachineState) (idx n : Nat)
    (hi : idx < 1024) (hn : n ≤ 1024)
    (hidx : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hcount : s.getReg .x19 = BitVec.ofNat 64 n) :
    let t := xmssAuthChoice.res.toState s
    t.getReg .x5 = BitVec.ofNat 64 (idx ^^^ 1) ∧
      t.pc = if idx ^^^ 1 < n then 0x1f70 else 0x1f90 := by
  let t := xmssAuthChoice.res.toState s
  have ha : idx ^^^ 1 < 1024 := sibling_lt (k := 9) hi
  have hx : t.getReg .x5 = BitVec.ofNat 64 (idx ^^^ 1) := by
    change s.getReg .x20 ^^^ BitVec.ofNat 64 1 = _
    rw [hidx]
    exact word_xor_ofNat _ _ (hi.trans (by decide)) (by decide)
  refine ⟨hx, ?_⟩
  change (if !BitVec.ult (t.getReg .x5) (s.getReg .x19) then (0x1f90 : Word) else 0x1f70) = _
  rw [hx, hcount]
  simp only [BitVec.ult, word_toNat_of_lt _ (ha.trans (by decide)),
    word_toNat_of_lt _ (hn.trans_lt (by decide))]
  split <;> simp_all

private theorem xmssZero_steps (s : MachineState) (dst : Nat) (hp : s.pc = 0x1f90)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0) :
    let t := xmssAuthZero.res.toState s
    Steps Images.signImage s 2 2 t ∧
      MemNode t dst (0, 0) ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  have hd0 : s.getReg .x21 + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans hd
  have hd8 : s.getReg .x21 + 8#64 = BitVec.ofNat 64 (dst + 8) := by rw [hd]; exact word_addNat dst 8
  have hobl : xmssAuthZero.res.obligs s := by
    change accessValid (s.getReg .x21 + 8#64) 8 = true ∧ accessValid (s.getReg .x21 + 0#64) 8 = true
    rw [hd8, hd0]
    exact ⟨word_access (hbound.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0xbe0 by omega).trans (by decide)) halign⟩
  have hm (a : Word) : (xmssAuthZero.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then 0 else
        if a = BitVec.ofNat 64 dst then 0 else s.getMem a := by
    change (if a = s.getReg .x21 + 8#64 then 0 else
      if a = s.getReg .x21 + 0#64 then 0 else s.getMem a) = _
    rw [hd8, hd0]
  exact ⟨blockSteps xmssAuthZero hp hobl, nodeStore ((show dst + 8 < 0xbe0 by omega).trans (by decide)) hm⟩

structure XmssLevelState (l : Fin 4) (tree : Word) (height n idx dst : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  countReg : s.getReg .x19 = BitVec.ofNat 64 n
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  target : s.getReg .x20 = BitVec.ofNat 64 idx
  sigPtr : s.getReg .x21 = BitVec.ofNat 64 dst

private theorem xmssAuthSlot (h : Hash) (l : Fin 4) (tree : Word) (height n idx dst : Nat)
    (s : MachineState) (hp : s.pc = 0x1f68) (hs : XmssLevelState l tree (height + 1) n idx dst s)
    (hi : idx < 1024) (hn : n ≤ 1024) (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0)
    (nodes : Nat → Node) (hrow : NodeRow s 0x5000 n nodes) :
    ∃ t c, Segment h s t c ∧ c.Fits 14 14 0 0 ∧
      XmssParentReady l tree (height + 1) 0 (n / 2) t ∧
      t.getReg .x19 = BitVec.ofNat 64 n ∧ t.getReg .x20 = BitVec.ofNat 64 (idx / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (dst + 16) ∧
      MemNode t dst (if idx ^^^ 1 < n then nodes (idx ^^^ 1) else (0#64, 0#64)) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let u := xmssAuthChoice.res.toState s
  let sib := idx ^^^ 1
  let node := if sib < n then nodes sib else (0, 0)
  have hc := Segment.ordinary h (signBlockSteps xmssAuthChoice (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  obtain ⟨hsib, hpu⟩ := xmssAuthChoice_pc s idx n hi hn hs.target hs.countReg
  have ready : ∃ v c, Segment h s v c ∧ c.Fits 10 10 0 0 ∧ v.pc = 0x1f98 ∧
      XmssLevelState l tree (height + 1) n idx dst v ∧ MemNode v dst node ∧
      Frame s v (fun a => a = dst ∨ a = dst + 8) := by
    by_cases hlt : sib < n
    · let v := xmssCapture.res.toState u
      obtain ⟨hv, hpv, hm, hf⟩ := xmssCapture_steps u sib dst (nodes sib)
        (hpu.trans (if_pos hlt)) hsib hs.sigPtr (sibling_lt (k := 9) hi) halign hbound
        ⟨(hrow _ hlt).1, (hrow _ hlt).2⟩
      exact ⟨v, _, hc.trans (Segment.ordinary h hv), by decide, hpv,
        ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩,
        by simpa only [node, if_pos hlt] using hm, hf⟩
    · let v := xmssAuthZero.res.toState u
      obtain ⟨hv, hm, hf⟩ := xmssZero_steps u dst (hpu.trans (if_neg hlt)) hs.sigPtr halign hbound
      exact ⟨v, _, hc.trans (Segment.ordinary h hv), by decide, rfl,
        ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩,
        by simpa only [node, if_neg hlt] using hm, hf⟩
  obtain ⟨v, c, hv, hcost, hpv, hready, hnode, hf⟩ := ready
  let t := xmssPairsInit.res.toState v
  have ht := Segment.ordinary h (blockSteps xmssPairsInit hpv trivial)
  have hcnt : t.getReg .x24 = BitVec.ofNat 64 (n / 2) := by
    change v.getReg .x19 >>> 1 = _; rw [hready.countReg]; exact word_ushift_ofNat _ _ (hn.trans_lt (by decide))
  have hidx : t.getReg .x20 = BitVec.ofNat 64 (idx / 2) := by
    change v.getReg .x20 >>> 1 = _; rw [hready.target]; exact word_ushift_ofNat _ _ (hi.trans (by decide))
  have hdst : t.getReg .x21 = BitVec.ofNat 64 (dst + 16) := by
    change v.getReg .x21 + 16 = _; rw [hready.sigPtr]; exact word_addNat dst 16
  exact ⟨t, _, hv.trans ht, hcost.add (show (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 by decide),
    ⟨rfl, hready.layer, hready.treeReg, hready.heightReg, rfl, hcnt, hready.inputBase, hready.outputBase⟩,
    hready.countReg, hidx, hdst, ⟨hnode.1, hnode.2⟩, hf⟩

private theorem xmssLevelBranch_pc (s : MachineState) (n : Nat)
    (hc : s.getReg .x19 = BitVec.ofNat 64 n) (hb : n ≤ 1024) :
    (xmssLevelBranch.res.toState s).pc = if n ≤ 1 then 0x207c else 0x1f68 := by
  change (if !BitVec.ult 1#64 (s.getReg .x19) then (0x207c : Word) else 0x1f68) = _
  rw [hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt (by decide)), show (1#64).toNat = 1 from rfl]
  split <;> simp_all

private theorem xmssLevelBranch_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x1f60) :
    Segment h s (xmssLevelBranch.res.toState s) ⟨2, 2, 0, 0⟩ :=
  Segment.ordinary h (signBlockSteps xmssLevelBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)

private theorem xmssCount_le (n height : Nat) : Spec.xmssLevelCount n height ≤ n := by
  induction height with
  | zero => rfl
  | succ height ih => rw [Spec.xmssLevelCount_succ_right]; omega

private theorem xmssCount_large (l : Fin 4) (k : Nat) (hk : k < htH l) :
    1 < Spec.xmssLevelCount (htN l) k := by
  fin_cases l
  · change k < 9 at hk; interval_cases k <;> decide
  · change k < 10 at hk; interval_cases k <;> decide
  · change k < 9 at hk; interval_cases k <;> decide
  · change k < 9 at hk; interval_cases k <;> decide

private def xmssLevelWrites (dst a : Nat) : Prop :=
  wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨ a = dst ∨ a = dst + 8

/-- Save this level's authentication node and fold the active row in place. -/
theorem xmssLevel_steps (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height idx dst : Nat) (s : MachineState) (hp : s.pc = 0x1f60) (hh : height < htH l)
    (hs : XmssLevelState l tree (height + 1) (Spec.xmssLevelCount (htN l) height) idx dst s)
    (hi : idx < 1024) (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0xbe0)
    (rows : NodeRow s 0x5000 (Spec.xmssLevelCount (htN l) height) (Spec.xmssNodeF h seed l tree height)) :
    let n := Spec.xmssLevelCount (htN l) height
    let sib := idx ^^^ 1
    ∃ t c, Segment h s t c ∧ c.Fits (39 * (n / 2) + 33) (168 * (n / 2) + 33) (n / 2) (n / 2) ∧
      t.pc = 0x1f60 ∧ XmssLevelState l tree (height + 2) (Spec.xmssLevelCount (htN l) (height + 1))
        (idx / 2) (dst + 16) t ∧
      NodeRow t 0x5000 (Spec.xmssLevelCount (htN l) (height + 1)) (Spec.xmssNodeF h seed l tree (height + 1)) ∧
      MemNode t dst (if sib < n then Spec.xmssNodeF h seed l tree height sib else (0#64, 0#64)) ∧
      Frame s t (xmssLevelWrites dst) := by
  let n := Spec.xmssLevelCount (htN l) height
  let u := xmssLevelBranch.res.toState s
  have hn : n ≤ 1024 := (xmssCount_le _ _).trans (by fin_cases l <;> decide)
  have hn' : 1 < n := xmssCount_large l height hh
  have hh' : height < 15 := hh.trans_le (by fin_cases l <;> decide)
  have hu := xmssLevelBranch_steps h s hp
  have hpu : u.pc = 0x1f68 :=
    (xmssLevelBranch_pc s n hs.countReg hn).trans (if_neg (Nat.not_le_of_lt hn'))
  obtain ⟨v, ca, hv, hac, hvReady, hvCount, hvIdx, hvDst, hvSlot, hvFrame⟩ :=
    xmssAuthSlot h l tree height n idx dst u hpu
      ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩
      hi hn ha hd _ (fun i hi => ⟨(rows i hi).1, (rows i hi).2⟩)
  have hvRow : NodeRow v 0x5000 n (Spec.xmssNodeF h seed l tree height) := by
    intro i hi'
    have hb : 0x5000 + 16 * i + 8 < 0x9000 := by omega
    exact hvFrame.node (hb.trans (by decide)) (by omega) (by omega) ⟨(rows i hi').1, (rows i hi').2⟩
  obtain ⟨w, cb, hw, hbc, hwReady, hwRows⟩ :=
    xmssMergeRow h seed l tree height (n / 2) v hh' (by omega) hvReady (by change 2 * (n / 2) ≤ n; omega)
      (fun i hi' => hvRow i (by omega))
  obtain ⟨x, cc, hx, hcc, hpx, hxl, hxt, hxCount, hxHeight, hxIdx, hxDst, hxIn, hxOut, hxRow, hxFrame⟩ :=
    xmssPromoteOdd h seed l tree height n v w rfl hn hn' hwReady hvCount hvRow hwRows
  let t := xmssAdvance.res.toState x
  have ht : Segment h x t ⟨4, 4, 0, 0⟩ := Segment.ordinary h (blockSteps xmssAdvance hpx trivial)
  have htCount : t.getReg .x19 = BitVec.ofNat 64 (Spec.xmssLevelCount (htN l) (height + 1)) := by
    change (x.getReg .x19 + 1) >>> 1 = _
    rw [hxCount, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat,
      word_ushift_ofNat _ _ ((show n + 1 < 1026 by omega).trans (by decide)),
      Spec.xmssLevelCount_succ_right]
    rfl
  have htHeight : t.getReg .x22 = BitVec.ofNat 64 (height + 2) := by
    change x.getReg .x22 + 1 = _
    rw [hxHeight]
    exact word_addNat (height + 1) 1
  have hslot : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have htSlot := hxFrame.node hslot (by omega) (by omega)
    (hwReady.outside.node hslot (by omega) (by omega) hvSlot)
  have hframeA : Frame s v (xmssLevelWrites dst) := hvFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframeB : Frame v w (xmssLevelWrites dst) :=
    hwReady.outside.weaken (fun a h => h.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1, by omega⟩)))
  have hframeC : Frame w t (xmssLevelWrites dst) := hxFrame.weaken (fun a h => by
    unfold xmssLevelWrites; exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine ⟨t, _, (((hu.trans hv).trans hw).trans hx).trans ht, ?_, rfl,
    ⟨hxl, hxt, htHeight, htCount, hxIn, hxOut, hxIdx.trans (hwReady.target.trans hvIdx),
      hxDst.trans (hwReady.sigPtr.trans hvDst)⟩, ?_, ⟨htSlot.1, htSlot.2⟩,
    (hframeA.trans hframeB).trans hframeC⟩
  · have hdCost : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
    have huCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
    have hc := (((huCost.add hac).add hbc).add hcc).add hdCost
    have hes : 2 + 14 + (39 * (n / 2) + 1) + 12 + 4 = 39 * (n / 2) + 33 := by omega
    have hec : 2 + 14 + (168 * (n / 2) + 1) + 12 + 4 = 168 * (n / 2) + 33 := by omega
    rw [hes, hec] at hc
    simpa only [Nat.zero_add, Nat.add_zero] using hc
  · rw [Spec.xmssLevelCount_succ_right]
    intro i hi'
    exact ⟨(hxRow i hi').1, (hxRow i hi').2⟩

/-- Fold the tree to the root and store all remaining authentication nodes. -/
theorem xmssLevels (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (sig target : Nat) (htarget : target < htN l)
    (hsig : sig + 16 * htH l ≤ 0xbe0) (ha : sig % 8 = 0) :
    ∀ (rem level : Nat) (s : MachineState), level + rem = htH l →
    s.pc = 0x1f60 →
    XmssLevelState l tree (level + 1) (Spec.xmssLevelCount (htN l) level)
      (target / 2 ^ level) (sig + 16 * level) s →
    NodeRow s 0x5000 (Spec.xmssLevelCount (htN l) level) (Spec.xmssNodeF h seed l tree level) →
    let links := Spec.xmssLevelCount (htN l) level - 1
    ∃ t c, Segment h s t c ∧ c.Fits (33 * rem + 39 * links + 2) (33 * rem + 168 * links + 2) links links ∧
      t.pc = 0x207c ∧ t.getReg .x8 = BitVec.ofNat 64 l.val ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      MemNode t 0x5000 (Spec.xmssRootF h seed l tree) ∧
      (∀ i : Fin (htH l), level ≤ i.val → MemNode t (sig + 16 * i.val) (Spec.xmssAuthF h seed l tree target i)) ∧
      Frame s t (fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨
        (sig + 16 * level ≤ a ∧ a < sig + 16 * htH l)) := by
  intro rem
  induction rem with
  | zero =>
    intro level s htotal hp hr hn
    have hl : level = htH l := by omega
    subst level
    let t := xmssLevelBranch.res.toState s
    have hc : s.getReg .x19 = BitVec.ofNat 64 1 := by simpa only [Spec.xmssLevelCount_top] using hr.countReg
    have hpc : t.pc = 0x207c := (xmssLevelBranch_pc s 1 hc (by decide)).trans (if_pos (by decide))
    have hroot := hn 0 (by rw [Spec.xmssLevelCount_top]; decide)
    refine ⟨t, ⟨2, 2, 0, 0⟩, xmssLevelBranch_steps h s hp, ?_, hpc, hr.layer, hr.inputBase, hr.outputBase,
      ⟨hroot.1, hroot.2⟩, ?_, Frame.refl _ _⟩
    · simp [Spec.xmssLevelCount_top, Cost.Fits]
    · intro i hi
      have := i.isLt
      omega
  | succ rem ih =>
    intro level s htotal hp hr hm
    let n := Spec.xmssLevelCount (htN l) level
    let m := Spec.xmssLevelCount (htN l) (level + 1)
    let dst := sig + 16 * level
    let idx := target / 2 ^ level
    have hlevel : level < htH l := by omega
    have hn : 1 < n := xmssCount_large l level hlevel
    have hm' : m = (n + 1) / 2 := Spec.xmssLevelCount_succ_right _ _
    have hb : idx < 1024 := (Nat.div_le_self _ _).trans_lt
      (htarget.trans_le (by fin_cases l <;> decide))
    obtain ⟨u, ca, hu, hac, hpu, huReady, huRow, huAuth, huFrame⟩ :=
      xmssLevel_steps h seed l tree level idx dst s hp hlevel hr hb (by dsimp [dst]; omega)
        (by dsimp [dst]; omega) hm
    have hidx : idx / 2 = target / 2 ^ (level + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hdst : dst + 16 = sig + 16 * (level + 1) := by dsimp [dst]; omega
    rw [hidx, hdst] at huReady
    obtain ⟨t, cb, ht, hbc, hpt, htl, hti, hto, htr, htAuth, htFrame⟩ :=
      ih (level + 1) u (by omega) hpu huReady huRow
    refine ⟨t, _, hu.trans ht, ?_, hpt, htl, hti, hto, htr, ?_,
      (huFrame.weaken ?_).trans (htFrame.weaken ?_)⟩
    · have hcount : n / 2 + (m - 1) = n - 1 := by omega
      obtain ⟨haS, haC, haB, haQ⟩ := hac
      obtain ⟨hbS, hbC, hbB, hbQ⟩ := hbc
      change ca.steps + cb.steps ≤ 33 * (rem + 1) + 39 * (n - 1) + 2 ∧
        ca.cycles + cb.cycles ≤ 33 * (rem + 1) + 168 * (n - 1) + 2 ∧
        ca.blocks + cb.blocks = n - 1 ∧ ca.calls + cb.calls = n - 1
      change ca.steps ≤ 39 * (n / 2) + 33 at haS
      change ca.cycles ≤ 168 * (n / 2) + 33 at haC
      change ca.blocks = n / 2 at haB
      change ca.calls = n / 2 at haQ
      change cb.steps ≤ 33 * rem + 39 * (m - 1) + 2 at hbS
      change cb.cycles ≤ 33 * rem + 168 * (m - 1) + 2 at hbC
      change cb.blocks = m - 1 at hbB
      change cb.calls = m - 1 at hbQ
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro i hi
      by_cases he : i.val = level
      · have hb : dst + 8 < 0xbe0 := by dsimp [dst]; omega
        have hslot := htFrame.node (hb.trans (by decide))
          (by dsimp [dst]; omega) (by dsimp [dst]; omega) huAuth
        simpa only [Spec.xmssAuthF, he, idx, n, dst] using hslot
      · exact htAuth i (by omega)
    · intro a hwa
      unfold xmssLevelWrites at hwa
      rcases hwa with hw | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (by dsimp [dst] at hw; omega))
      · exact Or.inr (Or.inr (by dsimp [dst] at hw; omega))
    · intro a hwa
      rcases hwa with hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (by omega))

end ShrincsGolfCandidate.V3.SignHtXmss
