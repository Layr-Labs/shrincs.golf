import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.R2aSigner
import ShrincsGolfCandidate.V3.R2aHtLayout

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

theorem htLeafWord (x : Nat) (hx : x < 2 ^ 64) (n : Nat) (hn : 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ n - 1) = BitVec.ofNat 64 (x % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have ha := Nat.lt_of_le_of_lt (Nat.sub_le (2 ^ n) 1) hn
  have hb := (Nat.mod_lt x (Nat.two_pow_pos n)).trans hn
  rw [BitVec.toNat_and, word_toNat_of_lt _ hx, word_toNat_of_lt _ ha, word_toNat_of_lt _ hb,
    Nat.and_two_pow_sub_one_eq_mod]

abbrev wotsScratch (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d8)

private def writesScratch (r : Result) : Bool :=
  r.st.mem.all (fun p => p.1.base.isNone && decide (wotsScratch p.1.off.toNat))

private theorem scratchFrame {r : Result} (s : MachineState) (h : writesScratch r = true) :
    Frame s (r.toState s) wotsScratch := by
  apply Frame.of_result
  intro p hp
  have hw := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hb : p.1.base = none := by cases he : p.1.base <;> simp_all
  simpa only [Addr.eval, hb] using hw.2

shrincs_block xmssParentBranch := symRunAux {} (signSlice 0x1f4c 1) 0x1f4c 1 SymState.init
shrincs_block xmssParentRequest := pathRun {noAlias := true} Images.signImage 0 27 0x1f50 hashBases
shrincs_block xmssParentStore := pathRun {} Images.signImage 0x1f4c 25 0x1fb4 hashBases

structure XmssParentReady (l : Fin 4) (tree : Word) (height p count : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1f4c
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  parent : s.getReg .x23 = BitVec.ofNat 64 p
  countReg : s.getReg .x24 = BitVec.ofNat 64 count
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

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
    (xmssParentBranch.res.toState s).pc = if p < count then 0x1f50 else 0x1b44 := by
  change (if !BitVec.ult (s.getReg .x23) (s.getReg .x24) then (0x1b44 : Word) else 0x1f50) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem xmssParentStore_mem (s : MachineState) (p : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hsmall : p < 512) :
    let a := 0x5000 + 16 * p
    let t := xmssParentStore.res.toState s
    xmssParentStore.res.obligs s ∧
      MemNode t a (s.getMem 0x2200, merkleHi (s.getMem 0x2208) (s.getMem 0x2210)) ∧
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
      if addr = BitVec.ofNat 64 (a + 8) then merkleHi (s.getMem 0x2208) (s.getMem 0x2210)
      else if addr = BitVec.ofNat 64 a then s.getMem 0x2200 else s.getMem addr := by
    change (if addr = (s.getReg .x23 <<< 4) + 0x5008 then merkleHi (s.getMem 0x2208) (s.getMem 0x2210)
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
    · change t.getMem (BitVec.ofNat 64 (a + 8)) = merkleHi (s.getMem 0x2208) (s.getMem 0x2210)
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
    ∃ t c, Segment h s t c ∧ c.Fits 46 178 1 1 ∧ XmssParentReady l tree height (p + 1) count t ∧
      MemNode t (0x5000 + 16 * p) (loNode (h (reqXmssNode l.val height p tree left right))) ∧
      MemRoot t 0x2200 (h (reqXmssNode l.val height p tree left right)) ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧ Frame s t (fun a => wotsScratch a ∨ a = 0x5000 + 16 * p ∨ a = 0x5000 + 16 * p + 8) := by
  let b := xmssParentBranch.res.toState s
  have hbranch : b.pc = 0x1f50 :=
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
  have hn : MemNode t (0x5000 + 16 * p) (loNode ans) :=
    ⟨hstore.1, hstore.2.trans (merkleHelper_hi ans)⟩
  have hroot : MemRoot t 0x2200 ans :=
    ⟨(hframe 0x2200 (by decide) (by omega)).trans rfl, (hframe 0x2208 (by decide) (by omega)).trans rfl,
      (hframe 0x2210 (by decide) (by omega)).trans rfl, (hframe 0x2218 (by decide) (by omega)).trans rfl⟩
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
    hn, hroot, rfl, rfl, rfl, hf.trans (hframe.weaken (fun _ hw => Or.inr hw))⟩
  change post.getReg .x23 + 1 = _
  rw [hp']
  exact word_addNat p 1

structure XmssRowEnd (l : Fin 4) (tree : Word) (height count : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x1b44
  layer : t.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : t.getReg .x9 = tree
  heightReg : t.getReg .x22 = BitVec.ofNat 64 height
  countReg : t.getReg .x24 = BitVec.ofNat 64 count
  inputBase : t.getReg .x10 = 0x2000
  outputBase : t.getReg .x12 = 0x2200
  target : t.getReg .x20 = s.getReg .x20
  sigPtr : t.getReg .x21 = s.getReg .x21
  active : t.getReg .x19 = s.getReg .x19
  outside : Frame s t (fun a =>
    ((0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d8)) ∨
    (0x5000 ≤ a ∧ a < 0x5000 + 16 * count))

/-- Merge a complete row of XMSS children in place, one hash per parent. -/
theorem xmssMergeRow (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height count : Nat) (s : MachineState) (hh : height < 15) (hc : count ≤ 512)
    (hs : XmssParentReady l tree (height + 1) 0 count s)
    (hactive : 2 * count ≤ R2a.Spec.xmssLevelCount (htN l) height)
    (hm : NodeRow s 0x5000 (2 * count) (R2a.Spec.xmssNodeF h seed l tree height)) :
    ∃ t c, Segment h s t c ∧ c.Fits (46 * count + 1) (178 * count + 1) count count ∧
      XmssRowEnd l tree (height + 1) count s t ∧
      NodeRow t 0x5000 count (R2a.Spec.xmssNodeF h seed l tree (height + 1)) ∧
      (count = 1 → MemRoot t 0x2200 (h (reqXmssNode l.val (height + 1) 0 tree
        (R2a.Spec.xmssNodeF h seed l tree height 0) (R2a.Spec.xmssNodeF h seed l tree height 1)))) := by
  let children := R2a.Spec.xmssNodeF h seed l tree height
  let parents := R2a.Spec.xmssNodeF h seed l tree (height + 1)
  let written := fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x5000 + 16 * count)
  let inv := fun p t => XmssParentReady l tree (height + 1) p count t ∧
    FoldRow t 0x5000 count p children parents ∧
    t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧
    Frame s t written ∧
    (∀ q, p = q + 1 → MemRoot t 0x2200
      (h (reqXmssNode l.val (height + 1) q tree (children (2 * q)) (children (2 * q + 1)))))
  have advance (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 46 178 1 1 ∧ inv (i + 1) u := by
    obtain ⟨hl, hr⟩ := ht.2.1.children hi
    obtain ⟨u, c, hu, hcost, hready, hnode, hroot, hx20, hx21, hx19, hf⟩ :=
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
      change MemNode u _ (R2a.Spec.xmssNodeF h seed l tree (height + 1) i)
      rw [R2a.Spec.xmssNodeF, if_pos (show 2 * i + 1 < R2a.Spec.xmssLevelCount (htN l) height by omega)]
      exact hnode
    refine ⟨u, c, hu, hcost, hready, ht.2.1.next hi hlim hdisj hnode' hf,
      hx20.trans ht.2.2.1, hx21.trans ht.2.2.2.1, hx19.trans ht.2.2.2.2.1, ht.2.2.2.2.2.1.trans hw, ?_⟩
    intro q hq
    have hqi : q = i := by omega
    subst hqi
    exact hroot
  have hinit : inv 0 s := ⟨hs, by intro i hi; simpa using hm i hi, rfl, rfl, rfl, Frame.refl _ _,
    fun q hq => absurd hq (by omega)⟩
  obtain ⟨t, c, ht, hcost, hend⟩ := countedLoop h inv 46 178 1 1 advance s hinit
  let u := xmssParentBranch.res.toState t
  have hp : u.pc = 0x1b44 :=
    (xmssParentBranch_pc t count count hend.1.parent hend.1.countReg le_rfl hc).trans (if_neg (by omega))
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h
    (signBlockSteps xmssParentBranch (s := t) (signSlice_code (by decide) (by decide) (by decide))
      (hend.1.pc ▸ SymState.init_toState t) trivial)
  have hcost' := Cost.Fits.add hcost (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide)
  have hm' := hend.2.1.finish
  refine ⟨u, _, ht.trans hu, by simpa only [Nat.one_mul, Nat.add_zero] using hcost',
    ⟨hp, hend.1.layer, hend.1.treeReg, hend.1.heightReg, hend.1.countReg,
      hend.1.inputBase, hend.1.outputBase, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2.1⟩,
    fun i hi => ⟨(hm' i hi).1, (hm' i hi).2⟩, ?_⟩
  intro hone
  have hr := hend.2.2.2.2.2.2 0 (by omega)
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

shrincs_block xmssOddBranch := symRunAux {} (signSlice 0x1b44 2) 0x1b44 2 SymState.init
shrincs_block xmssPromote := pathRun {} Images.signImage 0x1b74 11 0x1b4c SymState.init
shrincs_block xmssAdvance := pathRun {} Images.signImage 0x1f04 5 0x1b74 SymState.init
shrincs_block xmssFinish := pathRun {} Images.signImage 0x1b90 25 0x1b84 hashBases

private theorem xmssOddBranch_pc (s : MachineState) (n : Nat)
    (hn : n ≤ 1024) (hcount : s.getReg .x19 = BitVec.ofNat 64 n) :
    (xmssOddBranch.res.toState s).pc = if n % 2 = 0 then 0x1b74 else 0x1b4c := by
  change (if (s.getReg .x19 &&& 1#64) == 0#64 then (0x1b74 : Word) else 0x1b4c) = _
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
    (hp : s.pc = 0x1b4c) (hn : 1 < n) (hb : n ≤ 1024)
    (hcount : s.getReg .x19 = BitVec.ofNat 64 n)
    (hpairs : s.getReg .x24 = BitVec.ofNat 64 (n / 2))
    (hnode : MemNode s (0x5000 + 16 * (n - 1)) node) :
    let t := xmssPromote.res.toState s
    Steps Images.signImage s 10 10 t ∧ t.pc = 0x1b74 ∧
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
    · unfold MEMORY_BYTES
      dsimp [src]
      omega
    · dsimp [src]
      omega
  have validDst (off : Nat) (ho : off ≤ 8) (ha : off % 8 = 0) : accessValid (BitVec.ofNat 64 (dst + off)) 8 = true := by
    apply word_access
    · unfold MEMORY_BYTES
      dsimp [dst]
      omega
    · dsimp [dst]
      omega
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
    (hn : n = R2a.Spec.xmssLevelCount (htN l) height) (hb : n ≤ 1024) (hpos : 1 < n)
    (hr : XmssRowEnd l tree (height + 1) (n / 2) s t)
    (hs : s.getReg .x19 = BitVec.ofNat 64 n)
    (children : NodeRow s 0x5000 n (R2a.Spec.xmssNodeF h seed l tree height))
    (parents : NodeRow t 0x5000 (n / 2) (R2a.Spec.xmssNodeF h seed l tree (height + 1))) :
    ∃ u c, Segment h t u c ∧ c.Fits 12 12 0 0 ∧ u.pc = 0x1b74 ∧
      u.getReg .x8 = BitVec.ofNat 64 l.val ∧ u.getReg .x9 = tree ∧
      u.getReg .x19 = BitVec.ofNat 64 n ∧ u.getReg .x22 = BitVec.ofNat 64 (height + 1) ∧
      u.getReg .x20 = t.getReg .x20 ∧ u.getReg .x21 = t.getReg .x21 ∧
      u.getReg .x10 = 0x2000 ∧ u.getReg .x12 = 0x2200 ∧
      NodeRow u 0x5000 ((n + 1) / 2) (R2a.Spec.xmssNodeF h seed l tree (height + 1)) ∧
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
    have hkeep := hr.outside.node (hslot.trans (by decide)) (by omega)
      (by omega) hcNode
    let node := R2a.Spec.xmssNodeF h seed l tree height (n - 1)
    let u := xmssPromote.res.toState v
    obtain ⟨hstep, hpu, hw, hf⟩ :=
      xmssPromote_steps v n node (hpc.trans (if_neg he)) hpos hb hc hr.countReg hkeep
    refine ⟨u, _, Segment.ordinary h (hbStep.trans hstep), by decide, hpu, hr.layer,
      hr.treeReg, hc, hr.heightReg, rfl, rfl, hr.inputBase, hr.outputBase, ?_, hf⟩
    intro i hi
    by_cases hj : i = n / 2
    · subst i
      rw [R2a.Spec.xmssNodeF, if_neg (show ¬ 2 * (n / 2) + 1 < R2a.Spec.xmssLevelCount (htN l) height by
        rw [← hn]
        omega)]
      simpa only [node, hlast] using hw
    · have hsmall : i < n / 2 := by omega
      have hlt : 0x5000 + 16 * i + 8 < 0x9000 := by omega
      exact hf.node (hlt.trans (by decide)) (by omega) (by omega) (parents i hsmall)

/-- Copy the raw 256-bit XMSS root from the hash output to the digest input of the next layer. -/
theorem xmssFinish_steps {s : MachineState} {l : Fin 4} {root : BitVec 256}
    (hp : s.pc = 0x1b84) (hl : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hi : s.getReg .x10 = 0x2000) (ho : s.getReg .x12 = 0x2200)
    (hr : MemRoot s 0x2200 root) :
    let t := xmssFinish.res.toState s
    Steps Images.signImage s 12 12 t ∧ t.pc = 0x1b90 ∧
      MemRoot t 0x2240 root ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      Frame s t (fun a => a = 0x2240 ∨ a = 0x2248 ∨ a = 0x2250 ∨ a = 0x2258 ∨ a = 0x2480) := by
  refine ⟨hashBasesSteps xmssFinish hp hi ho trivial, rfl, ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩, ?_, rfl, rfl,
    Frame.of_constant_writes s xmssFinish.res _ (by decide +kernel)⟩
  change s.getReg .x8 + 1 = _
  rw [hl]
  exact word_addNat l.val 1

shrincs_block xmssCapture := pathRun {noAlias := true} Images.signImage 0x1f3c 9 0x1f14 SymState.init
shrincs_block xmssAuthChoice := symRunAux {} (signSlice 0x1f0c 2) 0x1f0c 2 SymState.init
shrincs_block xmssAuthZero := pathRun {} Images.signImage 0x1f3c 3 0x1f34 SymState.init
shrincs_block xmssPairsInit := pathRun {} Images.signImage 0x1f4c 5 0x1f3c SymState.init
shrincs_block xmssLevelBranch := symRunAux {} (signSlice 0x1f04 2) 0x1f04 2 SymState.init

/-- Save the sibling for this XMSS level and initialize the parent index. -/
private theorem xmssCapture_steps (s : MachineState) (idx dst : Nat) (node : Node)
    (hp : s.pc = 0x1f14) (hi : s.getReg .x5 = BitVec.ofNat 64 idx)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (hidx : idx < 1024)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0)
    (hm : MemNode s (0x5000 + 16 * idx) node) :
    let t := xmssCapture.res.toState s
    Steps Images.signImage s 8 8 t ∧ t.pc = 0x1f3c ∧ MemNode t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let t := xmssCapture.res.toState s
  let a := 0x5000 + 16 * idx
  have haBound : a + 8 < 0x9000 := by dsimp [a]; omega
  have hdBound : dst + 8 < 2 ^ 64 :=
    (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have hd0 : dst < 2 ^ 64 := (show dst ≤ dst + 8 by omega).trans_lt hdBound
  have ha0 : a < 2 ^ 64 := (show a < 0x9000 by omega).trans (by decide)
  have ha1 : a + 8 < 2 ^ 64 := haBound.trans (by decide)
  have hload0 :
      (s.getReg .x5 <<< 4) + 0x5000 = BitVec.ofNat 64 a := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5000 = _
    rw [hi, word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hload1 :
      (s.getReg .x5 <<< 4) + 0x5008 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5008 = _
    rw [hi, word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hdst1 : s.getReg .x21 + 8 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd]
    exact word_addNat dst 8
  have hvalidDst0 : accessValid (s.getReg .x21) 8 = true := by
    rw [hd]
    exact word_access ((show dst + 8 ≤ 0xbe0 by omega).trans (by decide)) halign
  have hvalidDst1 : accessValid (s.getReg .x21 + 8) 8 = true := by
    rw [hdst1]
    exact word_access (hbound.trans (by decide)) (by omega)
  have hvalidLoad0 : accessValid ((s.getReg .x5 <<< 4) + 0x5000) 8 = true := by
    rw [hload0]
    exact word_access (haBound.le.trans (by decide)) (by dsimp [a]; omega)
  have hvalidLoad1 : accessValid ((s.getReg .x5 <<< 4) + 0x5008) 8 = true := by
    rw [hload1]
    apply word_access
    · have h : a + 16 ≤ 0x9000 := by dsimp [a]; omega
      exact h.trans (by decide)
    · dsimp [a]
      omega
  have hne :
      (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21 := by
    rw [hload1, hd]
    exact word_neNat ha1 hd0 (by dsimp [a]; omega)
  have hdz : s.getReg .x21 + 0#64 = s.getReg .x21 := add_zero _
  have hobl : xmssCapture.res.obligs s := by
    simp only [xmssCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨hvalidDst1, ?_, hvalidLoad1, ?_, hvalidLoad0⟩
    · rw [hdz]
      change (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21
      exact hne
    · rw [hdz]
      exact hvalidDst0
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
      t.pc = if idx ^^^ 1 < n then 0x1f14 else 0x1f34 := by
  let t := xmssAuthChoice.res.toState s
  have ha : idx ^^^ 1 < 1024 := sibling_lt (k := 9) hi
  have hx : t.getReg .x5 = BitVec.ofNat 64 (idx ^^^ 1) := by
    change s.getReg .x20 ^^^ BitVec.ofNat 64 1 = _
    rw [hidx]
    exact word_xor_ofNat _ _ (hi.trans (by decide)) (by decide)
  refine ⟨hx, ?_⟩
  change (if !BitVec.ult (t.getReg .x5) (s.getReg .x19) then (0x1f34 : Word) else 0x1f14) = _
  rw [hx, hcount]
  simp only [BitVec.ult, word_toNat_of_lt _ (ha.trans (by decide)),
    word_toNat_of_lt _ (hn.trans_lt (by decide))]
  split <;> simp_all

private theorem xmssZero_steps (s : MachineState) (dst : Nat) (hp : s.pc = 0x1f34)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0) :
    let t := xmssAuthZero.res.toState s
    Steps Images.signImage s 2 2 t ∧
      MemNode t dst (0, 0) ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  have hd0 : s.getReg .x21 + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans hd
  have hd8 : s.getReg .x21 + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd]
    exact word_addNat dst 8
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
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  target : s.getReg .x20 = BitVec.ofNat 64 idx
  sigPtr : s.getReg .x21 = BitVec.ofNat 64 dst

private theorem xmssAuthSlot (h : Hash) (l : Fin 4) (tree : Word) (height n idx dst : Nat)
    (s : MachineState) (hp : s.pc = 0x1f0c) (hs : XmssLevelState l tree (height + 1) n idx dst s)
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
  have ready : ∃ v c, Segment h s v c ∧ c.Fits 10 10 0 0 ∧ v.pc = 0x1f3c ∧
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
    change v.getReg .x19 >>> 1 = _
    rw [hready.countReg]
    exact word_ushift_ofNat _ _ (hn.trans_lt (by decide))
  have hidx : t.getReg .x20 = BitVec.ofNat 64 (idx / 2) := by
    change v.getReg .x20 >>> 1 = _
    rw [hready.target]
    exact word_ushift_ofNat _ _ (hi.trans (by decide))
  have hdst : t.getReg .x21 = BitVec.ofNat 64 (dst + 16) := by
    change v.getReg .x21 + 16 = _
    rw [hready.sigPtr]
    exact word_addNat dst 16
  exact ⟨t, _, hv.trans ht, hcost.add (show (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 by decide),
    ⟨rfl, hready.layer, hready.treeReg, hready.heightReg, rfl, hcnt, hready.inputBase, hready.outputBase⟩,
    hready.countReg, hidx, hdst, ⟨hnode.1, hnode.2⟩, hf⟩

private theorem xmssLevelBranch_pc (s : MachineState) (n : Nat)
    (hc : s.getReg .x19 = BitVec.ofNat 64 n) (hb : n ≤ 1024) :
    (xmssLevelBranch.res.toState s).pc = if n ≤ 1 then 0x1b84 else 0x1f0c := by
  change (if !BitVec.ult 1#64 (s.getReg .x19) then (0x1b84 : Word) else 0x1f0c) = _
  rw [hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt (by decide)), show (1#64).toNat = 1 from rfl]
  split <;> simp_all

private theorem xmssLevelBranch_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x1f04) :
    Segment h s (xmssLevelBranch.res.toState s) ⟨2, 2, 0, 0⟩ :=
  Segment.ordinary h (signBlockSteps xmssLevelBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)

private theorem xmssCount_le (n height : Nat) : R2a.Spec.xmssLevelCount n height ≤ n := by
  induction height with
  | zero => rfl
  | succ height ih =>
    rw [R2a.Spec.xmssLevelCount_succ_right]
    omega

private theorem xmssCount_large (l : Fin 4) (k : Nat) (hk : k < htH l) :
    1 < R2a.Spec.xmssLevelCount (htN l) k := by
  fin_cases l
  · change k < 9 at hk
    interval_cases k <;> decide
  · change k < 10 at hk
    interval_cases k <;> decide
  · change k < 9 at hk
    interval_cases k <;> decide
  · change k < 9 at hk
    interval_cases k <;> decide

private theorem xmssCount_index (n i : Nat) (hi : i < n) (k : Nat) :
    i / 2 ^ k < R2a.Spec.xmssLevelCount n k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, R2a.Spec.xmssLevelCount_succ_right]
    omega

private def xmssLevelWrites (dst a : Nat) : Prop :=
  wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨ a = dst ∨ a = dst + 8

/-- Save this level's authentication node and fold the active row in place. -/
theorem xmssLevel_steps (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height idx dst : Nat) (s : MachineState) (hp : s.pc = 0x1f04) (hh : height < htH l)
    (hs : XmssLevelState l tree (height + 1) (R2a.Spec.xmssLevelCount (htN l) height) idx dst s)
    (hi : idx < 1024) (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0xbe0)
    (rows : NodeRow s 0x5000 (R2a.Spec.xmssLevelCount (htN l) height) (R2a.Spec.xmssNodeF h seed l tree height)) :
    let n := R2a.Spec.xmssLevelCount (htN l) height
    let sib := idx ^^^ 1
    ∃ t c, Segment h s t c ∧ c.Fits (46 * (n / 2) + 33) (178 * (n / 2) + 33) (n / 2) (n / 2) ∧
      t.pc = 0x1f04 ∧ XmssLevelState l tree (height + 2) (R2a.Spec.xmssLevelCount (htN l) (height + 1))
        (idx / 2) (dst + 16) t ∧
      NodeRow t 0x5000 (R2a.Spec.xmssLevelCount (htN l) (height + 1)) (R2a.Spec.xmssNodeF h seed l tree (height + 1)) ∧
      MemNode t dst (if sib < n then R2a.Spec.xmssNodeF h seed l tree height sib else (0#64, 0#64)) ∧
      (height + 1 = htH l → MemRoot t 0x2200 (R2a.Spec.xmssRootF h seed l tree)) ∧
      Frame s t (xmssLevelWrites dst) := by
  let n := R2a.Spec.xmssLevelCount (htN l) height
  let u := xmssLevelBranch.res.toState s
  have hn : n ≤ 1024 := (xmssCount_le _ _).trans (by fin_cases l <;> decide)
  have hn' : 1 < n := xmssCount_large l height hh
  have hh' : height < 15 := hh.trans_le (by fin_cases l <;> decide)
  have hu := xmssLevelBranch_steps h s hp
  have hpu : u.pc = 0x1f0c :=
    (xmssLevelBranch_pc s n hs.countReg hn).trans (if_neg (Nat.not_le_of_lt hn'))
  obtain ⟨v, ca, hv, hac, hvReady, hvCount, hvIdx, hvDst, hvSlot, hvFrame⟩ :=
    xmssAuthSlot h l tree height n idx dst u hpu
      ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩
      hi hn ha hd _ (fun i hi => ⟨(rows i hi).1, (rows i hi).2⟩)
  have hvRow : NodeRow v 0x5000 n (R2a.Spec.xmssNodeF h seed l tree height) := by
    intro i hi'
    have hb : 0x5000 + 16 * i + 8 < 0x9000 := by omega
    exact hvFrame.node (hb.trans (by decide)) (by omega) (by omega) ⟨(rows i hi').1, (rows i hi').2⟩
  obtain ⟨w, cb, hw, hbc, hwReady, hwRows, hwRoot⟩ :=
    xmssMergeRow h seed l tree height (n / 2) v hh' (by omega) hvReady (by change 2 * (n / 2) ≤ n; omega)
      (fun i hi' => hvRow i (by omega))
  obtain ⟨x, cc, hx, hcc, hpx, hxl, hxt, hxCount, hxHeight, hxIdx, hxDst, hxIn, hxOut, hxRow, hxFrame⟩ :=
    xmssPromoteOdd h seed l tree height n v w rfl hn hn' hwReady hvCount hvRow hwRows
  let t := xmssAdvance.res.toState x
  have ht : Segment h x t ⟨4, 4, 0, 0⟩ := Segment.ordinary h (blockSteps xmssAdvance hpx trivial)
  have htCount : t.getReg .x19 = BitVec.ofNat 64 (R2a.Spec.xmssLevelCount (htN l) (height + 1)) := by
    change (x.getReg .x19 + 1) >>> 1 = _
    rw [hxCount, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat,
      word_ushift_ofNat _ _ ((show n + 1 < 1026 by omega).trans (by decide)),
      R2a.Spec.xmssLevelCount_succ_right]
    rfl
  have htHeight : t.getReg .x22 = BitVec.ofNat 64 (height + 2) := by
    change x.getReg .x22 + 1 = _
    rw [hxHeight]
    exact word_addNat (height + 1) 1
  have hslot : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have htSlot := hxFrame.node hslot (by omega) (by omega)
    (hwReady.outside.node hslot (by omega) (by omega) hvSlot)
  have hframeA : Frame s v (xmssLevelWrites dst) :=
    hvFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframeB : Frame v w (xmssLevelWrites dst) :=
    hwReady.outside.weaken (fun a h => h.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1, by omega⟩)))
  have hframeC : Frame w t (xmssLevelWrites dst) := hxFrame.weaken (fun a h => by
    unfold xmssLevelWrites
    exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine ⟨t, _, (((hu.trans hv).trans hw).trans hx).trans ht, ?_, rfl,
    ⟨hxl, hxt, htHeight, htCount, hxIn, hxOut, hxIdx.trans (hwReady.target.trans hvIdx),
      hxDst.trans (hwReady.sigPtr.trans hvDst)⟩, ?_, ⟨htSlot.1, htSlot.2⟩, ?_,
    (hframeA.trans hframeB).trans hframeC⟩
  · have hdCost : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
    have huCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
    have hc := (((huCost.add hac).add hbc).add hcc).add hdCost
    have hes : 2 + 14 + (46 * (n / 2) + 1) + 12 + 4 = 46 * (n / 2) + 33 := by omega
    have hec : 2 + 14 + (178 * (n / 2) + 1) + 12 + 4 = 178 * (n / 2) + 33 := by omega
    rw [hes, hec] at hc
    simpa only [Nat.zero_add, Nat.add_zero] using hc
  · rw [R2a.Spec.xmssLevelCount_succ_right]
    intro i hi'
    exact ⟨(hxRow i hi').1, (hxRow i hi').2⟩
  · intro htop
    have hn2 : n = 2 := by
      have hp2 := R2a.Spec.xmssLevelCount_pre_top l
      rw [show htH l - 1 = height by omega] at hp2
      exact hp2
    have hr := hwRoot (by omega)
    have hx := R2aSigner.Frame.root hxFrame (a := 0x2200) (by decide) (by omega) (by omega) (by omega) (by omega) hr
    have he : R2a.Spec.xmssRootF h seed l tree = h (reqXmssNode l.val (height + 1) 0 tree
        (R2a.Spec.xmssNodeF h seed l tree height 0) (R2a.Spec.xmssNodeF h seed l tree height 1)) := by
      rw [R2a.Spec.xmssRootF, ← htop, Nat.add_sub_cancel]
    rw [he]
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩

/-- Fold the tree to the root and store all remaining authentication nodes. -/
theorem xmssLevels (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (sig target : Nat) (htarget : target < htN l)
    (hsig : sig + 16 * htH l ≤ 0xbe0) (ha : sig % 8 = 0) :
    ∀ (rem level : Nat) (s : MachineState), level + rem = htH l →
    s.pc = 0x1f04 →
    XmssLevelState l tree (level + 1) (R2a.Spec.xmssLevelCount (htN l) level)
      (target / 2 ^ level) (sig + 16 * level) s →
    NodeRow s 0x5000 (R2a.Spec.xmssLevelCount (htN l) level) (R2a.Spec.xmssNodeF h seed l tree level) →
    (level = htH l → MemRoot s 0x2200 (R2a.Spec.xmssRootF h seed l tree)) →
    let links := R2a.Spec.xmssLevelCount (htN l) level - 1
    ∃ t c, Segment h s t c ∧ c.Fits (33 * rem + 46 * links + 2) (33 * rem + 178 * links + 2) links links ∧
      t.pc = 0x1b84 ∧ t.getReg .x8 = BitVec.ofNat 64 l.val ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      MemRoot t 0x2200 (R2a.Spec.xmssRootF h seed l tree) ∧
      (∀ i : Fin (htH l), level ≤ i.val → MemNode t (sig + 16 * i.val) (R2a.Spec.xmssAuthF h seed l tree target i)) ∧
      Frame s t (fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨
        (sig + 16 * level ≤ a ∧ a < sig + 16 * htH l)) := by
  intro rem
  induction rem with
  | zero =>
    intro level s htotal hp hr hn hrt
    have hl : level = htH l := by omega
    subst level
    let t := xmssLevelBranch.res.toState s
    have hc : s.getReg .x19 = BitVec.ofNat 64 1 := by simpa only [R2a.Spec.xmssLevelCount_top] using hr.countReg
    have hpc : t.pc = 0x1b84 := (xmssLevelBranch_pc s 1 hc (by decide)).trans (if_pos (by decide))
    have hroot := hrt rfl
    refine ⟨t, ⟨2, 2, 0, 0⟩, xmssLevelBranch_steps h s hp, ?_, hpc, hr.layer, hr.inputBase, hr.outputBase,
      ⟨hroot.1, hroot.2.1, hroot.2.2.1, hroot.2.2.2⟩, ?_, Frame.refl _ _⟩
    · simp [R2a.Spec.xmssLevelCount_top, Cost.Fits]
    · intro i hi
      have := i.isLt
      omega
  | succ rem ih =>
    intro level s htotal hp hr hm _
    let n := R2a.Spec.xmssLevelCount (htN l) level
    let m := R2a.Spec.xmssLevelCount (htN l) (level + 1)
    let dst := sig + 16 * level
    let idx := target / 2 ^ level
    have hlevel : level < htH l := by omega
    have hn : 1 < n := xmssCount_large l level hlevel
    have hm' : m = (n + 1) / 2 := R2a.Spec.xmssLevelCount_succ_right _ _
    have hb : idx < 1024 := (Nat.div_le_self _ _).trans_lt
      (htarget.trans_le (by fin_cases l <;> decide))
    obtain ⟨u, ca, hu, hac, hpu, huReady, huRow, huAuth, huRoot, huFrame⟩ :=
      xmssLevel_steps h seed l tree level idx dst s hp hlevel hr hb (by dsimp [dst]; omega)
        (by dsimp [dst]; omega) hm
    have hidx : idx / 2 = target / 2 ^ (level + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hdst : dst + 16 = sig + 16 * (level + 1) := by dsimp [dst]; omega
    rw [hidx, hdst] at huReady
    obtain ⟨t, cb, ht, hbc, hpt, htl, hti, hto, htr, htAuth, htFrame⟩ :=
      ih (level + 1) u (by omega) hpu huReady huRow huRoot
    refine ⟨t, _, hu.trans ht, ?_, hpt, htl, hti, hto, htr, ?_,
      (huFrame.weaken ?_).trans (htFrame.weaken ?_)⟩
    · have hcount : n / 2 + (m - 1) = n - 1 := by omega
      obtain ⟨haS, haC, haB, haQ⟩ := hac
      obtain ⟨hbS, hbC, hbB, hbQ⟩ := hbc
      change ca.steps + cb.steps ≤ 33 * (rem + 1) + 46 * (n - 1) + 2 ∧
        ca.cycles + cb.cycles ≤ 33 * (rem + 1) + 178 * (n - 1) + 2 ∧
        ca.blocks + cb.blocks = n - 1 ∧ ca.calls + cb.calls = n - 1
      change ca.steps ≤ 46 * (n / 2) + 33 at haS
      change ca.cycles ≤ 178 * (n / 2) + 33 at haC
      change ca.blocks = n / 2 at haB
      change ca.calls = n / 2 at haQ
      change cb.steps ≤ 33 * rem + 46 * (m - 1) + 2 at hbS
      change cb.cycles ≤ 33 * rem + 178 * (m - 1) + 2 at hbC
      change cb.blocks = m - 1 at hbB
      change cb.calls = m - 1 at hbQ
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro i hi
      by_cases he : i.val = level
      · have hb : dst + 8 < 0xbe0 := by dsimp [dst]; omega
        have hslot := htFrame.node (hb.trans (by decide))
          (by dsimp [dst]; omega) (by dsimp [dst]; omega) huAuth
        simpa only [R2a.Spec.xmssAuthF, he, idx, n, dst] using hslot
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

shrincs_block wotsLinkRequest := pathRun {} Images.signImage 0 22 0x1dac hashBases
shrincs_block wotsLinkReturn := pathRun {} Images.signImage 0x1d50 20 0x1dfc hashBases

private def wotsLinkSavedRegs : List Reg := [.x13, .x19, .x20, .x22, .x23]

private def WotsLinkStable (s t : MachineState) : Prop :=
  ∀ r ∈ wotsLinkSavedRegs, t.getReg r = s.getReg r

private theorem WotsLinkStable.trans {s t u : MachineState} (h : WotsLinkStable s t)
    (h' : WotsLinkStable t u) : WotsLinkStable s u :=
  fun r hr => (h' r hr).trans (h r hr)

structure WotsLinkReady (l : Fin 4) (tree : Word) (lf chain step : Nat)
    (cur : Node129) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepReg : s.getReg .x14 = BitVec.ofNat 64 step
  currentLo : s.getReg .x26 = cur.1
  currentHi : s.getReg .x27 = cur.2.1
  currentTop : s.getReg .x15 = topBit64 cur.2.2
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private def wotsLinkHeader (l f c st : Word) : Word :=
  24 ||| (l <<< 8) ||| (f <<< 12) ||| (c <<< 24) ||| (st <<< 32)

private theorem wotsLinkHeader_eq (l f c st : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 23) (hs : st < 74) :
    wotsLinkHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c)
      (BitVec.ofNat 64 st) = w0WotsStep l f c st := by
  have ha : 24 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 24 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hd : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 32 := by omega
  have he : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 + st * 2 ^ 32 < 2 ^ 40 := by omega
  change (((BitVec.ofNat 64 24 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 c <<< 24)) ||| (BitVec.ofNat 64 st <<< 32) = _
  rw [word_or_shift 24 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)), word_or_shift _ c 24 hb (hd.trans (by decide)),
    word_or_shift _ st 32 hd (he.trans (by decide))]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (hc.trans (by decide : 23 < 256)), Nat.mod_eq_of_lt (hs.trans (by decide : 74 < 256))]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm c, Nat.mul_comm st]

private theorem wotsLinkRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsLinkRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsLinkHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21) (s.getReg .x14),
        s.getReg .x9, s.getReg .x26, s.getReg .x27, 0, 0, s.getReg .x15, 0] i) := by
  fin_cases i <;> rfl

private abbrev linkScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

/-- Hash a WOTS chain link and return to the signature capture test. -/
theorem wotsLink_steps (h : Hash) (l : Fin 4) (tree : Word) (lf chain step : Nat) (cur : Node129)
    (s : MachineState) (hpc : s.pc = 0x1dac) (hs : WotsLinkReady l tree lf chain step cur s)
    (hl : lf < 4096) (hc : chain < 23) (hstep : step < 74) :
    ∃ t c, Segment h s t c ∧ c.Fits 37 169 1 1 ∧ t.pc = 0x1d50 ∧
      WotsLinkReady l tree lf chain (step + 1) (loNode129 (h (reqWotsStep l.val lf chain step tree cur))) t ∧
      WotsLinkStable s t ∧ Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)) := by
  let pre := wotsLinkRequest.res.toState s
  let q := reqWotsStep l.val lf chain step tree cur
  let post := writeHash pre (h q)
  let t := wotsLinkReturn.res.toState post
  have hp := Segment.ordinary h (hashBasesSteps wotsLinkRequest hpc hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsLinkRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsLinkRequest_words s i
      rw [hs.layer, hs.leafReg, hs.chainReg, hs.stepReg, hs.treeReg, hs.currentLo, hs.currentHi, hs.currentTop,
        wotsLinkHeader_eq _ _ _ _ l.isLt hl hc hstep] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps wotsLinkReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hpFrame : Frame s pre linkScratch :=
    Frame.of_constant_writes s wotsLinkRequest.res linkScratch (by decide +kernel)
  have heFrame : Frame pre post linkScratch := by
    apply Frame.of_hash
    intro i
    change linkScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  refine ⟨t, _, (hp.trans he).trans ht, by decide, rfl,
    ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, ?_, rfl, chainHelper_hi (h q), chainHelper_top (h q), rfl, rfl⟩,
    ?_, hpFrame.trans heFrame⟩
  · change s.getReg .x14 + 1 = _
    rw [hs.stepReg]
    exact word_addNat step 1
  · intro r hr
    simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

shrincs_block wotsPrfRequest := pathRun {} Images.signImage 0 23 0x1ce4 hashBases

structure WotsPrfRegs (l : Fin 4) (tree : Word) (lf p : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 p
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private def wotsPrfHeader (l f p : Word) : Word :=
  5 ||| (l <<< 8) ||| (f <<< 12) ||| (p <<< 24)

private theorem wotsPrfHeader_eq (l f p : Nat) (hl : l < 4) (hf : f < 4096) (hp : p < 23) :
    wotsPrfHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 p) = w0PrfWots l f p := by
  have ha : 5 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 5 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hc : 5 + l * 2 ^ 8 + f * 2 ^ 12 + p * 2 ^ 24 < 2 ^ 32 := by omega
  change ((BitVec.ofNat 64 5 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 p <<< 24) = _
  rw [word_or_shift 5 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)),
    word_or_shift _ p 24 hb (hc.trans (by decide))]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (hp.trans (by decide : 23 < 256))]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm p]

private theorem wotsPrfRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsPrfRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsPrfHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21), s.getReg .x9,
        s.getMem 0, s.getMem 8, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

abbrev wotsPrfScratch (a : Nat) := 0x2000 ≤ a ∧ a < 0x2220

/-- Derive the 129-bit secret at the start of one WOTS chain. -/
theorem wotsPrf_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word) (lf p : Nat) (seed : Node)
    (hp : s.pc = 0x1ce4) (hs : WotsPrfRegs l tree lf p s)
    (hl : lf < 4096) (hp' : p < 23) (hk : MemNode s 0 seed) :
    let q := reqPrfWots l.val lf p tree seed
    let t := writeHash (wotsPrfRequest.res.toState s) (h q)
    Segment h s t ⟨21, 150, 1, 1⟩ ∧ t.pc = 0x1d38 ∧
      WotsPrfRegs l tree lf p t ∧
      MemNode t 0x2200 (rawNode (h q)) ∧ MemWord t 0x2210 ((h q).extractLsb' 128 64) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧ Frame s t wotsPrfScratch := by
  dsimp only
  let pre := wotsPrfRequest.res.toState s
  let q := reqPrfWots l.val lf p tree seed
  let t := writeHash pre (h q)
  have hpre := Segment.ordinary h (hashBasesSteps wotsPrfRequest hp hs.inputBase hs.outputBase trivial)
  have he : Segment h pre t ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsPrfRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsPrfRequest_words s i
      have hk0 : s.getMem 0 = seed.1 := hk.1
      have hk1 : s.getMem 8 = seed.2 := hk.2
      rw [hs.layer, hs.leafReg, hs.chainReg, hs.treeReg, hk0, hk1,
        wotsPrfHeader_eq _ _ _ l.isLt hl hp'] at hw
      exact hw
  have hf₁ := Frame.of_constant_writes s wotsPrfRequest.res wotsPrfScratch (by decide +kernel)
  have hf₂ : Frame pre t wotsPrfScratch := by
    apply Frame.of_hash
    intro i
    change wotsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  exact ⟨hpre.trans he, rfl, ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, rfl, rfl⟩,
    ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hf₁.trans hf₂⟩

shrincs_block wotsPrfReturn := pathRun {} Images.signImage 0x1d50 20 0x1d38 hashBases

set_option maxRecDepth 8192 in
theorem wotsPrfInit (h : Hash) (l : Fin 4) (tree : Word) (lf chain : Nat)
    (seed : Node) (s : MachineState) (hp : s.pc = 0x1ce4)
    (hs : WotsPrfRegs l tree lf chain s) (hl : lf < 4096) (hc : chain < 23)
    (hk : MemNode s 0 seed) (hw : s.getReg .x22 = BitVec.ofNat 64 (htW l)) :
    let node := R2a.Spec.wotsSkF h seed l tree lf chain
    ∃ t c, Segment h s t c ∧ c.Fits 38 170 1 1 ∧ t.pc = 0x1d50 ∧
      WotsLinkReady l tree lf chain 0 node t ∧
      t.getReg .x13 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧ Frame s t wotsPrfScratch := by
  let ans := h (reqPrfWots l.val lf chain tree seed)
  let pre := writeHash (wotsPrfRequest.res.toState s) ans
  let t := wotsPrfReturn.res.toState pre
  obtain ⟨ha, hp', hr, hlo, htop, hw', hc', hn, hi, hf⟩ := wotsPrf_steps h s l tree lf chain seed hp hs hl hc hk
  have ht := Segment.ordinary h (hashBasesSteps wotsPrfReturn hp' hr.inputBase hr.outputBase trivial)
  have htl : t.getReg .x26 = (loNode129 ans).1 := by
    change pre.getMem 0x2200 = ans.extractLsb' 0 64
    exact hlo.1
  have hth : t.getReg .x27 = (loNode129 ans).2.1 := by
    change chainHi (pre.getMem 0x2208) (pre.getMem 0x2210) = _
    rw [show pre.getMem 0x2208 = ans.extractLsb' 64 64 from hlo.2,
      show pre.getMem 0x2210 = ans.extractLsb' 128 64 from htop]
    exact chainHelper_hi ans
  have htt : t.getReg .x15 = topBit64 (loNode129 ans).2.2 := by
    change chainTop (pre.getMem 0x2210) = _
    rw [show pre.getMem 0x2210 = ans.extractLsb' 128 64 from htop]
    exact chainHelper_top ans
  have hready : WotsLinkReady l tree lf chain 0 (loNode129 ans) t :=
    ⟨hr.layer, hr.treeReg, hr.leafReg, hr.chainReg, rfl, htl, hth, htt, rfl, rfl⟩
  refine ⟨t, _, ha.trans ht, by decide, rfl, hready, ?_, hw', hc', hn, hi, hf⟩
  change pre.getReg .x22 + (-1 : Word) = _
  rw [hw'.trans hw]
  fin_cases l <;> decide

private def xmssInitSig (l : Fin 4) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x8 (.c (BitVec.ofNat 64 l.val))).set .x12 (.c 0x2200) }

shrincs_block xmssInit0 := pathRun {} Images.signImage 0x1ccc 20 0x1c9c (xmssInitSig 0)
shrincs_block xmssInit1 := pathRun {} Images.signImage 0x1ccc 20 0x1c9c (xmssInitSig 1)
shrincs_block xmssInit2 := pathRun {} Images.signImage 0x1ccc 20 0x1c9c (xmssInitSig 2)
shrincs_block xmssInit3 := pathRun {} Images.signImage 0x1ccc 20 0x1c9c (xmssInitSig 3)

def xmssInitResult (l : Fin 4) : Result :=
  ![xmssInit0.res, xmssInit1.res, xmssInit2.res, xmssInit3.res] l

theorem xmssInit_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1ccc 20 0x1c9c (xmssInitSig l) = some (xmssInitResult l) := by
  fin_cases l
  · exact xmssInit0
  · exact xmssInit1
  · exact xmssInit2
  · exact xmssInit3

theorem xmssInit_state (l : Fin 4) (s : MachineState) (hp : s.pc = 0x1c9c)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val) (ho : s.getReg .x12 = 0x2200) :
    (xmssInitSig l).toState s 0x1c9c = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hl.symm | exact ho.symm

structure XmssLeavesReady (l : Fin 4) (tree : Word) (i target : Nat) (s : MachineState) (atPC : Word := 0x1ccc) : Prop where
  pc : s.pc = atPC
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  index : s.getReg .x18 = BitVec.ofNat 64 i
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private def compressEntry (l : Fin 4) : SymState :=
  { hashBases with regs := hashBases.regs.set .x23 (.c (BitVec.ofNat 64 (htL l))) }

private theorem compressEntry_toState (s : MachineState) (l : Fin 4) (hp : s.pc = 0x1e4c)
    (hi : s.getReg .x10 = 0x2000) (ho : s.getReg .x12 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l)) :
    (compressEntry l).toState s 0x1e4c = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hi.symm | exact ho.symm | exact hn.symm

set_option maxRecDepth 8192 in
shrincs_block compress0 := pathRun {} Images.signImage 0 700 0x1e4c (compressEntry 0)
set_option maxRecDepth 8192 in
shrincs_block compress1 := pathRun {} Images.signImage 0 700 0x1e4c (compressEntry 1)
set_option maxRecDepth 8192 in
shrincs_block compress2 := pathRun {} Images.signImage 0 700 0x1e4c (compressEntry 2)
set_option maxRecDepth 8192 in
shrincs_block compress3 := pathRun {} Images.signImage 0 700 0x1e4c (compressEntry 3)

private def compressResult (l : Fin 4) : Result :=
  ![compress0.res, compress1.res, compress2.res, compress3.res] l

private theorem compress_checked (l : Fin 4) :
    pathRun {} Images.signImage 0 700 0x1e4c (compressEntry l) = some (compressResult l) := by
  fin_cases l
  · exact compress0
  · exact compress1
  · exact compress2
  · exact compress3

private def compressHeader (layer leaf : Word) : Word :=
  28 ||| (layer <<< 8) ||| (leaf <<< 12)

private theorem compressHeader_eq (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 4096) :
    compressHeader (BitVec.ofNat 64 layer) (BitVec.ofNat 64 leaf) = w0WotsCompress layer leaf := by
  have hlo : 28 + layer * 2 ^ 8 < 2 ^ 12 := by omega
  have hhi : 28 + layer * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  change (BitVec.ofNat 64 28 ||| (BitVec.ofNat 64 layer <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12) = _
  rw [word_or_shift 28 layer 8 (by decide) (hlo.trans (by decide)),
    word_or_shift _ leaf 12 hlo (hhi.trans (by decide))]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf]
  simp only [Nat.mul_comm layer, Nat.mul_comm leaf]

/-- Blocks of the layer-`l` leaf compression: six, or seven for the 23-chain layer. -/
def htCB (l : Fin 4) : Nat := if htL l ≤ 22 then 6 else 7

/-- Word index of the chain-top mask in the layer-`l` leaf compression packet. -/
def htMaskWord (l : Fin 4) : Nat := if htL l ≤ 22 then 46 else 48

private def compressWords (l : Fin 4) (s : MachineState) (i : Fin 56) : Word :=
  if i.val = 0 then compressHeader (s.getReg .x8) (s.getReg .x18)
  else if i.val = 1 then s.getReg .x9
  else if i.val < 2 + 2 * htL l then
    s.getMem (BitVec.ofNat 64 (0x3800 + 8 * (i.val - 2)))
  else if i.val = htMaskWord l then s.getMem 0x24c8
  else 0

set_option maxHeartbeats 4000000 in
private theorem compressResult_words (l : Fin 4) (s : MachineState) (i : Fin 56) :
    MemWord ((compressResult l).toState s) (0x2000 + 8 * i.val) (compressWords l s i) := by
  fin_cases l <;> fin_cases i <;> rfl

private theorem hashInput_seven {s : MachineState}
    (h₁₀ : s.getReg .x10 = 0x2000#64) (h₁₁ : s.getReg .x11 = 448#64)
    (words : Fin 56 → Word) (hm : ∀ i, MemWord s (0x2000 + 8 * i.val) (words i)) :
    hashInput s = ⟨6, Requests.packWords 56 words⟩ := by
  unfold hashInput
  rw [h₁₀, h₁₁]
  change (⟨6, readBuffer s 0x2000 (8 * 56)⟩ : Query) = _
  rw [readBuffer_packWords s _ words (by decide) (by decide) hm]

private theorem compressWords_entry (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : MemWord s 0x24c8 (wotsTopMask ends)) (k : Nat) (hk : htMaskWord l = k)
    (i : Nat) (hi : i < 56) :
    compressWords l s ⟨i, hi⟩ =
      if _h0 : i = 0 then w0WotsCompress l.val leaf
      else if _h1 : i = 1 then tree
      else if h : i < 2 + 2 * htL l then
        let c : Fin (htL l) := ⟨(i - 2) / 2, by omega⟩
        if (i - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
      else if i = k then wotsTopMask ends
      else 0#64 := by
  unfold compressWords
  rw [hk]
  dsimp only
  split
  · rw [hLayer, hLeaf, compressHeader_eq _ _ l.isLt hl]
  · split
    · exact hTree
    · split
      · rename_i hi'
        let j : Fin (htL l) := ⟨(i - 2) / 2, by omega⟩
        have hmem := hm j
        split
        · have ha : 0x3800 + 8 * (i - 2) = 0x3800 + 16 * j.val := by dsimp [j]; omega
          rw [ha]
          exact hmem.1
        · have ha : 0x3800 + 8 * (i - 2) = 0x3800 + 16 * j.val + 8 := by dsimp [j]; omega
          rw [ha]
          exact hmem.2
      · split
        · exact htop
        · rfl

/-- The leaf compression packet in memory is the R2a `WOTS_COMPRESS` query. -/
private theorem compressQuery (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : MemWord s 0x24c8 (wotsTopMask ends)) :
    let pre := (compressResult l).toState s
    hashArgumentsValid pre = true ∧
      hashInput pre = reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends ∧
      (reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends).blocks = htCB l := by
  dsimp only
  have h10 : ((compressResult l).toState s).getReg .x10 = 0x2000#64 := by fin_cases l <;> rfl
  have h12 : ((compressResult l).toState s).getReg .x12 = 0x2200#64 := by fin_cases l <;> rfl
  have hw := compressResult_words l s
  by_cases h22 : htL l ≤ 22
  · have h11 : ((compressResult l).toState s).getReg .x11 = 384#64 := by
      fin_cases l <;> first | rfl | exact absurd h22 (by decide)
    have hq : reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends =
        qBlock6 (htL l) h22 (w0WotsCompress l.val leaf) tree ends := dif_pos h22
    refine ⟨by simp only [hashArgumentsValid, h10, h11, h12]; decide, ?_, ?_⟩
    · rw [hashInput_six h10 h11 (fun i : Fin 48 => compressWords l s ⟨i.val, by omega⟩)
        (fun i => hw ⟨i.val, by omega⟩), hq]
      unfold qBlock6
      refine congrArg (fun bytes : Bytes 384 => (⟨5, bytes⟩ : Query)) ?_
      change packWords 48 _ = packWords 48 _
      congr 1
      funext i
      exact compressWords_entry l leaf tree s hLayer hLeaf hTree hl ends hm htop 46 (if_pos h22) i.val _
    · rw [hq, htCB, if_pos h22]
      rfl
  · have h11 : ((compressResult l).toState s).getReg .x11 = 448#64 := by
      fin_cases l <;> first | rfl | exact absurd (by decide) h22
    have hq : reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends =
        qBlock7 (htL l) (htL_le_23 l) (w0WotsCompress l.val leaf) tree ends := dif_neg h22
    refine ⟨by simp only [hashArgumentsValid, h10, h11, h12]; decide, ?_, ?_⟩
    · rw [hashInput_seven h10 h11 (compressWords l s) hw, hq]
      unfold qBlock7
      refine congrArg (fun bytes : Bytes 448 => (⟨6, bytes⟩ : Query)) ?_
      change packWords 56 _ = packWords 56 _
      congr 1
      funext i
      exact compressWords_entry l leaf tree s hLayer hLeaf hTree hl ends hm htop 48 (if_neg h22) i.val i.isLt
    · rw [hq, htCB, if_neg h22]
      rfl

abbrev wotsCompressWrites (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x21c0) ∨ (0x2200 ≤ a ∧ a < 0x2220)

private def xmssLeafRegs : List Reg := [.x12, .x8, .x9, .x18, .x19, .x20, .x10]

/-- Zero-pad the WOTS endpoints to six (or seven) blocks and issue the leaf compression query. -/
theorem wotsCompress_steps (h : Hash) (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hp : s.pc = 0x1e4c)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (hi : s.getReg .x10 = 0x2000) (ho : s.getReg .x12 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : MemWord s 0x24c8 (wotsTopMask ends)) :
    let query := reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends
    let t := writeHash ((compressResult l).toState s) (h query)
    ∃ c, Segment h s t c ∧ c.Fits 701 1700 (htCB l) 1 ∧ t.pc = 0x1ec4 ∧ MemRoot t 0x2200 (h query) ∧
      (∀ r ∈ xmssLeafRegs, t.getReg r = s.getReg r) ∧ Frame s t wotsCompressWrites := by
  dsimp only
  let pre := (compressResult l).toState s
  let query := reqWotsCompress (htL l) (htL_le_23 l) l.val leaf tree ends
  have hobl : (compressResult l).obligs s := by fin_cases l <;> trivial
  have hrun := pathRun_sound {} Images.signImage 0 s _ _ _ _ (compress_checked l)
    ((Oblig.all_iff s _).mp hobl)
  have hecall : fetch Images.signImage pre = some (.base .ECALL) :=
    hrun.2.2 (by fin_cases l <;> rfl)
  have hcut := hrun.1
  rw [compressEntry_toState s l hp hi ho hn] at hcut
  have h12 : pre.getReg .x12 = 0x2200#64 := by fin_cases l <;> rfl
  obtain ⟨hvalid, hq, hblocks⟩ := compressQuery l leaf tree s hLayer hLeaf hTree hl ends hm htop
  have hcall : Segment h pre (writeHash pre (h query)) ⟨1, 130 * htCB l, htCB l, 1⟩ := by
    have hseg := Segment.hash h hecall (by fin_cases l <;> rfl) hvalid hq
    rw [hblocks] at hseg
    exact hseg
  have hf : Frame s pre wotsCompressWrites := by
    apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel
  have he : Frame pre (writeHash pre (h query)) wotsCompressWrites := by
    apply Frame.of_hash
    rw [h12]
    intro i
    fin_cases i <;> decide
  refine ⟨_, (Segment.ordinary h hcut).trans hcall, by fin_cases l <;> decide,
    by fin_cases l <;> rfl, by fin_cases l <;> exact ⟨rfl, rfl, rfl, rfl⟩, ?_, hf.trans he⟩
  intro r hr
  simp only [xmssLeafRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases l <;> first | rfl | exact hi.symm | exact ho.symm

private theorem topSum_lt {k : Nat} (ends : Fin k → Node129) :
    (∑ c : Fin k, (ends c).2.2.toNat * 2 ^ c.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, Nat.mul_two]
    refine Nat.add_lt_add_of_lt_of_le (ih fun c => ends c.castSucc) ?_
    simpa only [Fin.val_last, Nat.one_mul] using
      Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ (ends (Fin.last k)).2.2.isLt)

/-- Appending an endpoint to the packed mask sets just the next bit. -/
theorem wotsTopMask_snoc {k : Nat} (ends : Fin (k + 1) → Node129) (hk : k < 64) :
    wotsTopMask (fun c : Fin k => ends c.castSucc) |||
        (topBit64 (ends (Fin.last k)).2.2 <<< k) = wotsTopMask ends := by
  unfold wotsTopMask topBit64
  rw [word_or_shift _ _ _ (topSum_lt _) ?_, Fin.sum_univ_castSucc]
  · rfl
  · have h := topSum_lt ends
    rw [Fin.sum_univ_castSucc] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk))

shrincs_block wotsEndpoint := pathRun {noAlias := true} Images.signImage 0x1ce0 15 0x1e14 SymState.init

private def wotsEndpointWrites (chain a : Nat) : Prop :=
  a = 0x3800 + 16 * chain ∨ a = 0x3800 + 16 * chain + 8 ∨ a = 0x24c8

/-- Save the endpoint and append its high bit to the mask used by WOTS compression. -/
theorem wotsEndpoint_steps (s : MachineState) (chain : Nat) (node : Node129)
    (hp : s.pc = 0x1e14) (hc : s.getReg .x21 = BitVec.ofNat 64 chain) (hch : chain < 23)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1)
    (htop : s.getReg .x15 = topBit64 node.2.2) :
    let t := wotsEndpoint.res.toState s
    Steps Images.signImage s 14 14 t ∧ t.pc = 0x1ce0 ∧ t.getReg .x21 = BitVec.ofNat 64 (chain + 1) ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 node) ∧
      MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 node.2.2 <<< chain)) ∧
      Frame s t (wotsEndpointWrites chain) := by
  let dst := 0x3800 + 16 * chain
  let t := wotsEndpoint.res.toState s
  have ha (off : Nat) :
      (s.getReg .x21 <<< 4) + BitVec.ofNat 64 (0x3800 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hc, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have hd0 : (s.getReg .x21 <<< 4) + 0x3800#64 = BitVec.ofNat 64 dst := ha 0
  have hd1 : (s.getReg .x21 <<< 4) + 0x3808#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hb : dst + 8 < 0x4000 := by dsimp [dst]; omega
  have h0 : dst < 2 ^ 64 := (show dst < 0x4000 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := hb.trans (by decide)
  have hne0 : 0x24c8#64 ≠ BitVec.ofNat 64 dst :=
    word_neNat (a := 0x24c8) (by decide) h0 (by dsimp [dst]; clear h0 h1; omega)
  have hne1 : 0x24c8#64 ≠ BitVec.ofNat 64 (dst + 8) :=
    word_neNat (a := 0x24c8) (by decide) h1 (by dsimp [dst]; clear h0 h1; omega)
  have hob : wotsEndpoint.res.obligs s := by
    simp only [wotsEndpoint.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change 0x24c8#64 ≠ (s.getReg .x21 <<< 4) + 0x3800#64 ∧
      0x24c8#64 ≠ (s.getReg .x21 <<< 4) + 0x3808#64 ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3808#64) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800#64) 8 = true
    rw [hd1, hd0]
    refine ⟨hne0, hne1, word_access ?_ ?_, word_access ?_ ?_⟩ <;> clear h0 h1
    · change dst + 8 + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
    · change dst + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
  have hshift : (s.getReg .x21).toNat % 64 = chain := by
    rw [hc, word_toNat_of_lt _ (hch.trans (by decide)), Nat.mod_eq_of_lt (hch.trans (by decide))]
  have hmem (a : Word) : t.getMem a =
      if a = 0x24c8#64 then s.getMem 0x24c8 ||| (topBit64 node.2.2 <<< chain)
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = 0x24c8#64 then s.getMem 0x24c8 ||| (s.getReg .x15 <<< ((s.getReg .x21).toNat % 64))
      else if a = (s.getReg .x21 <<< 4) + 0x3808#64 then s.getReg .x27
      else if a = (s.getReg .x21 <<< 4) + 0x3800#64 then s.getReg .x26 else s.getMem a) = _
    rw [hd1, hd0, hlo, hhi, htop, hshift]
  refine ⟨blockSteps wotsEndpoint hp hob, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · change s.getReg .x21 + 1 = _
    rw [hc]
    exact word_addNat chain 1
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    rw [hmem, if_neg hne0.symm, if_neg (word_neNat h0 h1 (by clear h0 h1; omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1
    rw [hmem, if_neg hne1.symm, if_pos rfl]
  · change t.getMem 0x24c8#64 = _
    rw [hmem, if_pos rfl]
  · intro j hj hout
    rw [hmem, if_neg (word_neNat (b := 0x24c8) hj (by decide) (fun e => hout (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hout (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hout (Or.inl e)))]

shrincs_block wotsTarget := symRunAux {} (signSlice 0x1d50 1) 0x1d50 1 SymState.init
shrincs_block wotsAtCapture := symRunAux {} (signSlice 0x1d54 6) 0x1d54 6 SymState.init
shrincs_block wotsCapture := pathRun {noAlias := true} Images.signImage 0x1da8 16 0x1d6c SymState.init
shrincs_block wotsChainDone := symRunAux {} (signSlice 0x1da8 1) 0x1da8 1 SymState.init

structure WotsLinkControl (target limit capture sig chain : Nat) (s : MachineState) : Prop where
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  limitReg : s.getReg .x13 = BitVec.ofNat 64 limit
  digitMem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture)
  sigBase : MemWord s 0x24a8 (BitVec.ofNat 64 sig)

def wotsSignatureWrites (l : Fin 4) (sig chain a : Nat) : Prop :=
  a = sig + 16 * chain ∨ a = sig + 16 * chain + 8 ∨ a = 0x2410 + 8 * l.val

structure WotsCaptured (s : MachineState) (l : Fin 4) (sig chain : Nat) (before : Word) (node : Node129) : Prop where
  low : MemNode s (sig + 16 * chain) (node129To128 node)
  top : MemWord s (0x2410 + 8 * l.val) (before ||| (topBit64 node.2.2 <<< chain))

def wotsTopWord (s : MachineState) (l : Fin 4) : Word :=
  s.getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val))

private theorem wotsCapture_mem (s : MachineState) (l : Fin 4) (sig chain : Nat) (node : Node129)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val) (hc : s.getReg .x21 = BitVec.ofNat 64 chain)
    (hs : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hch : chain < 23)
    (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1)
    (htop : s.getReg .x15 = topBit64 node.2.2) :
    let t := wotsCapture.res.toState s
    wotsCapture.res.obligs s ∧ WotsCaptured t l sig chain (wotsTopWord s l) node ∧
      Frame s t (wotsSignatureWrites l sig chain) := by
  let dst := sig + 16 * chain
  let top := 0x2410 + 8 * l.val
  let t := wotsCapture.res.toState s
  let adr := s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4)
  have he : adr = BitVec.ofNat 64 dst := by
    change s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4) = _
    rw [show s.getMem 0x24a8#64 = _ from hs, hc, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have hd0 : adr + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans he
  have hd8 : adr + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [he]
    exact word_addNat dst 8
  have htopAddr : (s.getReg .x8 <<< 3) + 0x2410#64 = BitVec.ofNat 64 top := by
    rw [hl, word_shiftNat, show (0x2410#64 : Word) = BitVec.ofNat 64 0x2410 from rfl, word_addNat]
    congr 1
    dsimp [top]
    omega
  have hp := l.isLt
  have hb : dst + 16 ≤ 0xbe0 := hbound
  have htopB : top + 8 ≤ 0x2430 := by dsimp [top]; omega
  have htopAl : top % 8 = 0 := by dsimp [top]; omega
  have h0 : dst < 2 ^ 64 := (show dst < 0xbe0 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have h2 : top < 2 ^ 64 := (show top < 0x2430 by omega).trans (by decide)
  have hn0 : BitVec.ofNat 64 top ≠ BitVec.ofNat 64 dst :=
    word_neNat h2 h0 (by dsimp [top]; clear h0 h1 h2; omega)
  have hn1 : BitVec.ofNat 64 top ≠ BitVec.ofNat 64 (dst + 8) :=
    word_neNat h2 h1 (by dsimp [top]; clear h0 h1 h2; omega)
  have hob : wotsCapture.res.obligs s := by
    simp only [wotsCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change ((s.getReg .x8 <<< 3) + 0x2410#64) ≠ adr + 0#64 ∧
      ((s.getReg .x8 <<< 3) + 0x2410#64) ≠ adr + 8#64 ∧
      accessValid ((s.getReg .x8 <<< 3) + 0x2410#64) 8 = true ∧
      accessValid (adr + 8#64) 8 = true ∧ accessValid (adr + 0#64) 8 = true
    rw [htopAddr, hd0, hd8]
    exact ⟨hn0, hn1, word_access (htopB.trans (by decide)) htopAl,
      word_access (hb.trans (by decide)) (by dsimp [dst]; clear h0 h1 h2; omega),
      word_access ((show dst + 8 ≤ 0xbe0 by clear h0 h1 h2; omega).trans (by decide))
        (by dsimp [dst]; clear h0 h1 h2; omega)⟩
  have hshift : (s.getReg .x21).toNat % 64 = chain := by
    rw [hc, word_toNat_of_lt _ (hch.trans (by decide)), Nat.mod_eq_of_lt (hch.trans (by decide))]
  have hmem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 top then wotsTopWord s l ||| (topBit64 node.2.2 <<< chain)
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = (s.getReg .x8 <<< 3) + 0x2410#64 then
      s.getMem ((s.getReg .x8 <<< 3) + 0x2410#64) ||| (s.getReg .x15 <<< ((s.getReg .x21).toNat % 64))
      else if a = adr + 8#64 then s.getReg .x27
      else if a = adr + 0#64 then s.getReg .x26 else s.getMem a) = _
    rw [htopAddr, hd8, hd0, hlo, hhi, htop, hshift]
    rfl
  refine ⟨hob, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    rw [hmem, if_neg hn0.symm, if_neg (word_neNat h0 h1 (by clear h0 h1 h2; omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1
    rw [hmem, if_neg hn1.symm, if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 top) = _
    rw [hmem, if_pos rfl]
  · intro j hj hout
    rw [hmem, if_neg (word_neNat hj h2 (fun e => hout (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hout (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hout (Or.inl e)))]

private theorem wotsAtCapture_pc (s : MachineState) (chain step capture limit : Nat)
    (hchain : s.getReg .x21 = BitVec.ofNat 64 chain) (hstep : s.getReg .x14 = BitVec.ofNat 64 step)
    (hmem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture))
    (hch : chain < 23) (hs : step ≤ limit) (hc : capture ≤ limit) (hlim : limit < 74) :
    wotsAtCapture.res.obligs s ∧
      (wotsAtCapture.res.toState s).pc = if step = capture then 0x1d6c else 0x1da8 := by
  have haddr : (s.getReg .x21 <<< 3) + 0x2320#64 = BitVec.ofNat 64 (0x2320 + 8 * chain) := by
    rw [hchain, word_shiftNat, show (0x2320#64 : Word) = BitVec.ofNat 64 0x2320 from rfl, word_addNat]
    congr 1
    omega
  refine ⟨?_, ?_⟩
  · change accessValid ((s.getReg .x21 <<< 3) + 0x2320#64) 8 = true
    rw [haddr]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  · change (if s.getReg .x14 != s.getMem ((s.getReg .x21 <<< 3) + 0x2320#64) then (0x1da8 : Word) else 0x1d6c) = _
    rw [haddr, hstep, show s.getMem (BitVec.ofNat 64 (0x2320 + 8 * chain)) = _ from hmem]
    by_cases he : step = capture
    · simp [he]
    · have hlim' : limit < 2 ^ 64 := hlim.trans (by decide)
      have hne := word_neNat (hs.trans_lt hlim') (hc.trans_lt hlim') he
      simp [he, hne]

private theorem wotsChainDone_pc (s : MachineState) (step limit : Nat)
    (hs : s.getReg .x14 = BitVec.ofNat 64 step) (hl : s.getReg .x13 = BitVec.ofNat 64 limit)
    (hb : step ≤ limit) (hlim : limit < 74) :
    (wotsChainDone.res.toState s).pc = if step < limit then 0x1dac else 0x1e14 := by
  change (if !BitVec.ult (s.getReg .x14) (s.getReg .x13) then (0x1e14 : Word) else 0x1dac) = _
  rw [hs, hl]
  have hl' : limit < 2 ^ 64 := hlim.trans (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt hl'), word_toNat_of_lt _ hl']
  split <;> simp_all

private theorem wotsLinkOfCaptured (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain step target limit capture sig : Nat) (cur : Node129)
    (hp : s.pc = 0x1d50) (hs : WotsLinkReady l tree lf chain step cur s)
    (hc : WotsLinkControl target limit capture sig chain s)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 23)
    (hstep : step ≤ limit) (hcap : lf = target → capture ≤ limit) (hlim : limit < 74)
    (ha : sig % 8 = 0) (hd : sig + 16 * chain + 16 ≤ 0xbe0) :
    ∃ t c, Segment h s t c ∧ c.Fits 23 23 0 0 ∧
      t.pc = (if step < limit then 0x1dac else 0x1e14) ∧
      WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig chain t ∧
      WotsLinkStable s t ∧
      (if lf = target ∧ step = capture then WotsCaptured t l sig chain (wotsTopWord s l) cur else True) ∧
      Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a) := by
  let u := wotsTarget.res.toState s
  have hu := Segment.ordinary h (signBlockSteps wotsTarget (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpu : u.pc = if lf = target then 0x1d54 else 0x1da8 := by
    change (if s.getReg .x18 != s.getReg .x20 then (0x1da8 : Word) else 0x1d54) = _
    rw [hs.leafReg, hc.targetReg]
    by_cases he : lf = target
    · simp [he]
    · have hne := word_neNat (hlf.trans (by decide)) (htarget.trans (by decide)) he
      simp [he, hne]
  have finish (v : MachineState) (c : Cost) (hv : Segment h s v c) (hcost : c.Fits 22 22 0 0)
      (hpv : v.pc = 0x1da8) (hr : WotsLinkReady l tree lf chain step cur v)
      (hctl : WotsLinkControl target limit capture sig chain v) (hst : WotsLinkStable s v)
      (hm : if lf = target ∧ step = capture then WotsCaptured v l sig chain (wotsTopWord s l) cur else True)
      (hf : Frame s v (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a)) :
      ∃ t c, Segment h s t c ∧ c.Fits 23 23 0 0 ∧
        t.pc = (if step < limit then 0x1dac else 0x1e14) ∧
        WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig chain t ∧
        WotsLinkStable s t ∧
        (if lf = target ∧ step = capture then WotsCaptured t l sig chain (wotsTopWord s l) cur else True) ∧
        Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a) := by
    let t := wotsChainDone.res.toState v
    have ht : Segment h v t ⟨1, 1, 0, 0⟩ :=
      Segment.ordinary h (signBlockSteps wotsChainDone (s := v)
        (signSlice_code (by decide) (by decide) (by decide)) (hpv ▸ SymState.init_toState v) trivial)
    refine ⟨t, _, hv.trans ht, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide),
      wotsChainDone_pc v step limit hr.stepReg hctl.limitReg hstep hlim,
      ⟨hr.layer, hr.treeReg, hr.leafReg, hr.chainReg, hr.stepReg, hr.currentLo, hr.currentHi, hr.currentTop,
        hr.inputBase, hr.outputBase⟩, ⟨hctl.targetReg, hctl.limitReg, hctl.digitMem, hctl.sigBase⟩,
      (fun r hr => (by cases r <;> rfl : t.getReg r = v.getReg r).trans (hst r hr)), ?_, hf⟩
    by_cases he : lf = target ∧ step = capture
    · rw [if_pos he] at hm ⊢
      exact ⟨⟨hm.low.1, hm.low.2⟩, hm.top⟩
    · rw [if_neg he]
      trivial
  by_cases hlt : lf = target
  · let v := wotsAtCapture.res.toState u
    obtain ⟨hob, hpv⟩ := wotsAtCapture_pc u chain step capture limit hs.chainReg hs.stepReg hc.digitMem
      hch hstep (hcap hlt) hlim
    have hv := Segment.ordinary h (signBlockSteps wotsAtCapture (s := u)
      (signSlice_code (by decide) (by decide) (by decide))
      ((hpu.trans (if_pos hlt)) ▸ SymState.init_toState u) hob)
    by_cases hsc : step = capture
    · let w := wotsCapture.res.toState v
      obtain ⟨hob', hsave, hf⟩ := wotsCapture_mem v l sig chain cur hs.layer hs.chainReg hc.sigBase hch ha hd
        hs.currentLo hs.currentHi hs.currentTop
      have hw := Segment.ordinary h (blockSteps wotsCapture (hpv.trans (if_pos hsc)) hob')
      have hkeep (a : Nat) (hal : a < 2 ^ 64) (hna : ¬ wotsSignatureWrites l sig chain a) :
          w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hf a hal hna
      have hdl : 0x2320 + 8 * chain < 0x23d8 := by omega
      have hsmall := l.isLt
      have hsaved : WotsCaptured w l sig chain (wotsTopWord s l) cur := ⟨hsave.low, hsave.top⟩
      refine finish w _ ((hu.trans hv).trans hw) (by decide) rfl
        ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
          hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.limitReg, (hkeep _ (hdl.trans (by decide)) (by unfold wotsSignatureWrites; omega)).trans hc.digitMem,
          (hkeep _ (by decide) (by unfold wotsSignatureWrites; omega)).trans hc.sigBase⟩ ?_
        (if_pos (show lf = target ∧ step = capture from ⟨hlt, hsc⟩) ▸ hsaved) (fun a h₁ h₂ => hf a h₁ (fun e => h₂ ⟨hlt, hsc, e⟩))
      intro r hr
      simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine finish v _ (hu.trans hv) (by decide) (hpv.trans (if_neg hsc))
        ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
          hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase⟩ ?_ ?_ (Frame.refl _ _)
      · intro r hr
        simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp [hsc]
  · refine finish u _ hu (by decide) (hpu.trans (if_neg hlt))
      ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
        hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase⟩ (fun r _ => by cases r <;> rfl)
      (by simp [hlt]) (Frame.refl _ _)

/-- Evaluate every WOTS chain link and retain the node for the selected digit. -/
theorem wotsChainLoop (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target limit capture sig : Nat) (start : Node129)
    (hp : s.pc = 0x1d50) (hs : WotsLinkReady l tree lf chain 0 start s)
    (hctl : WotsLinkControl target limit capture sig chain s)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 23) (hcap : lf = target → capture ≤ limit)
    (hlim : limit < 74) (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0) :
    let node := R2a.Spec.wotsChainF h l lf chain tree start 0
    ∃ t c, Segment h s t c ∧ c.Fits (60 * limit + 23) (192 * limit + 23) limit limit ∧
      t.pc = 0x1e14 ∧ WotsLinkReady l tree lf chain limit (node limit) t ∧
      WotsLinkControl target limit capture sig chain t ∧ WotsLinkStable s t ∧
      (lf = target → WotsCaptured t l sig chain (wotsTopWord s l) (node capture)) ∧
      Frame s t (fun a => linkScratch a ∨ lf = target ∧ wotsSignatureWrites l sig chain a) := by
  let node := R2a.Spec.wotsChainF h l lf chain tree start 0
  let written := fun a => linkScratch a ∨ lf = target ∧ wotsSignatureWrites l sig chain a
  let inv := fun i t =>
    t.pc = 0x1d50 ∧ WotsLinkReady l tree lf chain i (node i) t ∧
    WotsLinkControl target limit capture sig chain t ∧ WotsLinkStable s t ∧
    (lf = target → capture < i → WotsCaptured t l sig chain (wotsTopWord s l) (node capture)) ∧
    (capture ≥ i → wotsTopWord t l = wotsTopWord s l) ∧ Frame s t written
  have hdst : sig + 16 * chain + 8 < 2 ^ 64 :=
    (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
  have hl := l.isLt
  have htop : 0x2410 + 8 * l.val < 2 ^ 64 :=
    (show 0x2410 + 8 * l.val < 0x2430 by clear hdst; omega).trans (by decide)
  have carry (i : Nat) (t u : MachineState) (ht : inv i t)
      (hm : if lf = target ∧ i = capture then WotsCaptured u l sig chain (wotsTopWord t l) (node i) else True)
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites l sig chain a))
      (htgt : lf = target) (hbefore : capture ≤ i) :
      WotsCaptured u l sig chain (wotsTopWord s l) (node capture) := by
    by_cases he : i = capture
    · rw [if_pos ⟨htgt, he⟩, he, ht.2.2.2.2.2.1 (by clear hdst htop; omega)] at hm
      exact hm
    · have hsaved := ht.2.2.2.2.1 htgt (by clear hdst htop; omega)
      exact ⟨hf.node hdst (fun h => he h.2.1) (fun h => he h.2.1) hsaved.low,
        (hf _ htop (fun h => he h.2.1)).trans hsaved.top⟩
  have widen {t u : MachineState} {i : Nat}
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites l sig chain a)) :
      Frame t u written := hf.weaken (fun _ hw => Or.inr ⟨hw.1, hw.2.2⟩)
  have advance (i : Nat) (t : MachineState) (hi : i < limit) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 60 192 1 1 ∧ inv (i + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
      wotsLinkOfCaptured h t l tree lf chain i target limit capture sig (node i) ht.1 ht.2.1 ht.2.2.1
        hlf htarget hch hi.le hcap hlim halign hbound
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hsv, hfv⟩ :=
      wotsLink_steps h l tree lf chain i (node i) u (hpc.trans (if_pos hi)) hready hlf hch (hi.trans hlim)
    have hnode : loNode129 (h (reqWotsStep l.val lf chain i tree (node i))) = node (i + 1) := by
      calc
        _ = R2a.Spec.wotsChainF h l lf chain tree (node i) i 1 := rfl
        _ = node (i + 1) := by
          simpa only [Nat.zero_add] using R2a.Spec.wotsChainF_add h l lf chain tree start 0 i 1
    have hrv' : WotsLinkReady l tree lf chain (i + 1) (node (i + 1)) v := hnode ▸ hrv
    have hctl' : WotsLinkControl target limit capture sig chain v :=
      ⟨(hsv .x20 (by decide)).trans hcontrol.targetReg, (hsv .x13 (by decide)).trans hcontrol.limitReg,
        (hfv _ ((show 0x2320 + 8 * chain < 0x23d8 by clear hdst htop; omega).trans (by decide))
          (by clear hdst htop; omega)).trans hcontrol.digitMem,
        (hfv 0x24a8 (by decide) (by decide)).trans hcontrol.sigBase⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl',
      (ht.2.2.2.1.trans hstable).trans hsv, ?_, ?_,
      (ht.2.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))⟩
    · intro htgt hbefore
      have hm := carry i t u ht hmem hframe htgt (by clear hdst htop; omega)
      refine ⟨hfv.node hdst ?_ ?_ hm.low, (hfv _ htop (by clear hdst htop; omega)).trans hm.top⟩
      · change ¬ linkScratch (sig + 16 * chain)
        clear hdst htop
        omega
      · change ¬ linkScratch (sig + 16 * chain + 8)
        clear hdst htop
        omega
    · intro hi'
      exact (hfv _ htop (by clear hdst htop; omega)).trans
        ((hframe _ htop (fun h => by have := h.2.1; clear hdst htop; omega)).trans
          (ht.2.2.2.2.2.1 (by clear hdst htop; omega)))
  have hinit : inv 0 s :=
    ⟨hp, hs, hctl, fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h inv 60 192 1 1 advance s hinit
  obtain ⟨u, ca, ha, hcost, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
    wotsLinkOfCaptured h t l tree lf chain limit target limit capture sig (node limit)
      hdone.1 hdone.2.1 hdone.2.2.1 hlf htarget hch le_rfl hcap hlim halign hbound
  refine ⟨u, c.add ca, ht.trans ha, ?_, hpc.trans (if_neg (Nat.lt_irrefl _)), hready, hcontrol,
    hdone.2.2.2.1.trans hstable, fun htgt => carry limit t u hdone hmem hframe htgt (hcap htgt),
      hdone.2.2.2.2.2.2.trans (widen hframe)⟩
  simpa only [Nat.one_mul, Nat.add_zero] using hc.add hcost

shrincs_block wotsChainBranch := symRunAux {} (signSlice 0x1ce0 1) 0x1ce0 1 SymState.init

structure WotsRowReady (l : Fin 4) (tree : Word) (lf chain target : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1ce0
  regs : WotsPrfRegs l tree lf chain s
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)

private theorem wotsChainBranch_pc (s : MachineState) (l : Fin 4) (i : Nat)
    (hi : s.getReg .x21 = BitVec.ofNat 64 i) (hl : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (hsmall : i ≤ htL l) :
    (wotsChainBranch.res.toState s).pc = if i < htL l then 0x1ce4 else 0x1e4c := by
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x23) then (0x1e4c : Word) else 0x1ce4) = _
  have hb : htL l < 2 ^ 64 := (htL_le_23 l).trans_lt (by decide)
  rw [hi, hl]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private def wotsRowLocalWrites (l : Fin 4) (sig lf target chain a : Nat) : Prop :=
  wotsPrfScratch a ∨ (lf = target ∧ wotsSignatureWrites l sig chain a) ∨ wotsEndpointWrites chain a

private theorem wotsRowStep (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target sig digit : Nat) (seed : Node)
    (hs : WotsRowReady l tree lf chain target s) (hci : chain < htL l) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 digit))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (hcap : lf = target → digit ≤ htW l - 1) (ha : sig % 8 = 0) (hn : sig + 16 * htL l ≤ 0xbe0) :
    let node := R2a.Spec.wotsChainF h l lf chain tree (R2a.Spec.wotsSkF h seed l tree lf chain) 0
    ∃ t c, Segment h s t c ∧ c.Fits (76 + 60 * (htW l - 1)) (208 + 192 * (htW l - 1))
        (htW l) (htW l) ∧ WotsRowReady l tree lf (chain + 1) target t ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 (node (htW l - 1))) ∧
      MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 (node (htW l - 1)).2.2 <<< chain)) ∧
      (lf = target → WotsCaptured t l sig chain (wotsTopWord s l) (node digit)) ∧
      Frame s t (wotsRowLocalWrites l sig lf target chain) := by
  let b := wotsChainBranch.res.toState s
  have hp : b.pc = 0x1ce4 :=
    (wotsChainBranch_pc s l chain hs.regs.chainReg hs.chains hci.le).trans (if_pos hci)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps wotsChainBranch (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hch := hci.trans_le (htL_le_23 l)
  obtain ⟨v, cp, hv, hcp, hpv, hvReady, hvLim, hvW, hvChains, hvN, hvTgt, hvFrame⟩ :=
    wotsPrfInit h l tree lf chain seed b hp
      ⟨hs.regs.layer, hs.regs.treeReg, hs.regs.leafReg, hs.regs.chainReg, hs.regs.inputBase, hs.regs.outputBase⟩
      hlf hch ⟨hk.1, hk.2⟩ hs.width
  have hdBound : 0x2320 + 8 * chain < 0x23d8 := by omega
  have hdv : MemWord v (0x2320 + 8 * chain) (BitVec.ofNat 64 digit) :=
    (hvFrame _ (hdBound.trans (by decide)) (by omega)).trans hd
  have hsgv : MemWord v 0x24a8 (BitVec.ofNat 64 sig) :=
    (hvFrame _ (by decide) (by decide)).trans hsg
  have hlimit : htW l - 1 < 74 := by fin_cases l <;> decide
  have hslot : sig + 16 * chain + 16 ≤ 0xbe0 := by omega
  obtain ⟨w, cw, hw, hcw, hpw, hwReady, hwCtl, hwStable, hwCap, hwFrame⟩ :=
    wotsChainLoop h v l tree lf chain target (htW l - 1) digit sig _ hpv hvReady
      ⟨hvTgt.trans hs.targetReg, hvLim, hdv, hsgv⟩ hlf htarget hch hcap hlimit ha hslot
  let t := wotsEndpoint.res.toState w
  let node := R2a.Spec.wotsChainF h l lf chain tree (R2a.Spec.wotsSkF h seed l tree lf chain) 0
  obtain ⟨ht, hpt, htChain, htNode, htMask, htFrame⟩ :=
    wotsEndpoint_steps w chain (node (htW l - 1)) hpw hwReady.chainReg hch
      hwReady.currentLo hwReady.currentHi hwReady.currentTop
  have htop : w.getMem 0x24c8 = s.getMem 0x24c8 := by
    exact (hwFrame 0x24c8 (by decide) (by
      have := l.isLt
      unfold linkScratch wotsSignatureWrites
      omega)).trans (hvFrame _ (by decide) (by decide))
  have hm : MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 (node (htW l - 1)).2.2 <<< chain)) := by
    rw [← htop]
    exact htMask
  have hf₁ : Frame s v (wotsRowLocalWrites l sig lf target chain) :=
    hvFrame.weaken (fun _ hw => Or.inl hw)
  have hf₂ : Frame v w (wotsRowLocalWrites l sig lf target chain) := hwFrame.weaken (fun a hw =>
    hw.elim (fun h => Or.inl (h.elim (fun h => ⟨h.1, h.2.trans (by decide)⟩)
      (fun h => ⟨(by decide : 0x2000 ≤ 0x2200).trans h.1, h.2⟩))) (fun h => Or.inr (Or.inl h)))
  have hf₃ : Frame w t (wotsRowLocalWrites l sig lf target chain) :=
    htFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframe := (hf₁.trans hf₂).trans hf₃
  refine ⟨t, _, ((hb.trans hv).trans hw).trans (Segment.ordinary h ht), ?_,
    ⟨hpt, ⟨hwReady.layer, hwReady.treeReg, hwReady.leafReg, htChain, hwReady.inputBase, hwReady.outputBase⟩,
      hwCtl.targetReg, (hwStable .x19 (by decide)).trans (hvN.trans hs.count),
      (hwStable .x22 (by decide)).trans (hvW.trans hs.width),
      (hwStable .x23 (by decide)).trans (hvChains.trans hs.chains)⟩, htNode, hm, ?_, hframe⟩
  · have a : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have d : (⟨14, 14, 0, 0⟩ : Cost).Fits 14 14 0 0 := by decide
    have he := ((a.add hcp).add hcw).add d
    have hw : 1 + (htW l - 1) = htW l := by have := htW_pos l; omega
    have hes : 1 + 38 + (60 * (htW l - 1) + 23) + 14 = 76 + 60 * (htW l - 1) := by omega
    have hec : 1 + 170 + (192 * (htW l - 1) + 23) + 14 = 208 + 192 * (htW l - 1) := by omega
    rw [hes, hec] at he
    simpa only [Nat.zero_add, Nat.add_zero, hw] using he
  · intro hsel
    have hs' := hwCap hsel
    have haddr : sig + 16 * chain + 8 < 2 ^ 64 :=
      (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
    have htop : 0x2410 + 8 * l.val < 0x2430 := by have := l.isLt; omega
    have he : wotsTopWord v l = wotsTopWord s l :=
      hvFrame _ (htop.trans (by decide)) (by omega)
    rw [he] at hs'
    exact ⟨htFrame.node haddr (by unfold wotsEndpointWrites; omega) (by unfold wotsEndpointWrites; omega) hs'.low,
      (htFrame _ (htop.trans (by decide)) (by unfold wotsEndpointWrites; omega)).trans hs'.top⟩

def wotsRowWrites (l : Fin 4) (lf target sig a : Nat) : Prop :=
  wotsPrfScratch a ∨
    (lf = target ∧ ((sig ≤ a ∧ a < sig + 16 * htL l) ∨ a = 0x2410 + 8 * l.val)) ∨
    (0x3800 ≤ a ∧ a < 0x3970) ∨ a = 0x24c8

private theorem wotsTopMask_empty (f : Nat → Node129) :
    wotsTopMask (fun i : Fin 0 => f i.val) = 0 := by simp [wotsTopMask]

/-- Build all chain endpoints of one leaf and save the selected signature nodes. -/
theorem wotsRows (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : WotsRowReady l tree lf 0 target s) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hcap : lf = target → ∀ i < htL l, digit i ≤ htW l - 1)
    (ha : sig % 8 = 0) (hsigMin : 16 ≤ sig) (hn : sig + 16 * htL l ≤ 0xbe0)
    (hmask : MemWord s 0x24c8 0) (htop : lf = target → wotsTopWord s l = 0) :
    let node := fun i => R2a.Spec.wotsChainF h l lf i tree (R2a.Spec.wotsSkF h seed l tree lf i) 0
    let ends := fun i : Fin (htL l) => node i.val (htW l - 1)
    let saved := fun i : Fin (htL l) => node i.val (digit i.val)
    ∃ t c, Segment h s t c ∧ c.Fits ((76 + 60 * (htW l - 1)) * htL l + 1)
        ((208 + 192 * (htW l - 1)) * htL l + 1) (htW l * htL l) (htW l * htL l) ∧
      t.pc = 0x1e4c ∧ WotsRowReady l tree lf (htL l) target (t.setPC 0x1ce0) ∧
      (∀ j : Fin (htL l), MemNode t (0x3800 + 16 * j.val) (node129To128 (ends j))) ∧
      MemWord t 0x24c8 (wotsTopMask ends) ∧
      (lf = target → (∀ j : Fin (htL l), MemNode t (sig + 16 * j.val) (node129To128 (saved j))) ∧
        wotsTopWord t l = wotsTopMask saved) ∧ Frame s t (wotsRowWrites l lf target sig) := by
  let node := fun i => R2a.Spec.wotsChainF h l lf i tree (R2a.Spec.wotsSkF h seed l tree lf i) 0
  let ends := fun i => node i (htW l - 1)
  let saved := fun i => node i (digit i)
  let inv := fun p u =>
    WotsRowReady l tree lf p target u ∧
    (∀ i < p, MemNode u (0x3800 + 16 * i) (node129To128 (ends i))) ∧
    MemWord u 0x24c8 (wotsTopMask (fun i : Fin p => ends i.val)) ∧
    (lf = target → (∀ i < p, MemNode u (sig + 16 * i) (node129To128 (saved i))) ∧
      wotsTopWord u l = wotsTopMask (fun i : Fin p => saved i.val)) ∧ Frame s u (wotsRowWrites l lf target sig)
  have hsmall := l.isLt
  have hl22 := htL_le_23 l
  have step (i : Nat) (u : MachineState) (hi : i < htL l) (hu : inv i u) :
      ∃ v c, Segment h u v c ∧ c.Fits (76 + 60 * (htW l - 1)) (208 + 192 * (htW l - 1))
        (htW l) (htW l) ∧ inv (i + 1) v := by
    have hd' : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) :=
      (hu.2.2.2.2 (0x2320 + 8 * i) ((show 0x2320 + 8 * i < 0x23d8 by omega).trans (by decide))
        (by unfold wotsRowWrites wotsPrfScratch; omega)).trans (hd i hi)
    have hsg' : MemWord u 0x24a8 (BitVec.ofNat 64 sig) :=
      (hu.2.2.2.2 0x24a8 (by decide) (by unfold wotsRowWrites wotsPrfScratch; omega)).trans hsg
    have hk' := hu.2.2.2.2.node (by decide) (by unfold wotsRowWrites wotsPrfScratch; omega)
      (by unfold wotsRowWrites wotsPrfScratch; omega) hk
    obtain ⟨v, c, hv, hc, hr, hnode, hmask, hs, hf⟩ :=
      wotsRowStep h u l tree lf i target sig (digit i) seed hu.1 hi hlf htarget hk' hd' hsg' (fun he => hcap he i hi) ha hn
    refine ⟨v, c, hv, hc, hr, ?_, ?_, ?_, hu.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases he : j = i
      · simpa only [he, ends] using hnode
      · have hb : 0x3800 + 16 * j + 8 < 0x3970 := by omega
        exact hf.node (hb.trans (by decide)) (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
          (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
          (hu.2.1 j (by omega))
    · have hprev : u.getMem 0x24c8 = wotsTopMask (fun j : Fin i => ends j.val) := hu.2.2.1
      have he : wotsTopMask (fun j : Fin i => ends j.val) ||| (topBit64 (ends i).2.2 <<< i) =
          wotsTopMask (fun j : Fin (i + 1) => ends j.val) := by
        simpa only [Fin.val_castSucc, Fin.val_last] using
          wotsTopMask_snoc (fun j : Fin (i + 1) => ends j.val) (by omega)
      change MemWord v 0x24c8 (u.getMem 0x24c8 ||| (topBit64 (ends i).2.2 <<< i)) at hmask
      rwa [hprev, he] at hmask
    · intro hsel
      have hcap' := hs hsel
      have hprev := (hu.2.2.2.1 hsel).2
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · simpa only [he, saved] using hcap'.low
        · have hb : sig + 16 * j + 8 < 0xbe0 := by omega
          exact hf.node (hb.trans (by decide))
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
            ((hu.2.2.2.1 hsel).1 j (by omega))
      · have hm := hcap'.top
        change wotsTopWord v l = wotsTopWord u l ||| (topBit64 (saved i).2.2 <<< i) at hm
        have he : wotsTopMask (fun j : Fin i => saved j.val) ||| (topBit64 (saved i).2.2 <<< i) =
            wotsTopMask (fun j : Fin (i + 1) => saved j.val) := by
          simpa only [Fin.val_castSucc, Fin.val_last] using
            wotsTopMask_snoc (fun j : Fin (i + 1) => saved j.val) (by omega)
        rwa [hprev, he] at hm
    · intro a hwa
      unfold wotsRowLocalWrites wotsSignatureWrites wotsEndpointWrites at hwa
      rcases hwa with hw | ⟨he, hw | hw | hw⟩ | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inl ⟨he, Or.inr hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr hw))
  have init : inv 0 s := ⟨hs, fun i h => (Nat.not_lt_zero i h).elim,
    by simpa only [wotsTopMask_empty] using hmask,
    fun he => ⟨fun i h => (Nat.not_lt_zero i h).elim, by simpa only [wotsTopMask_empty] using htop he⟩,
    Frame.refl _ _⟩
  obtain ⟨u, c, hu, hc, hdone⟩ := countedLoop h inv _ _ _ _ step s init
  let t := wotsChainBranch.res.toState u
  have hpc : t.pc = 0x1e4c :=
    (wotsChainBranch_pc u l _ hdone.1.regs.chainReg hdone.1.chains le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps wotsChainBranch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_, hpc,
    ⟨rfl, ⟨hdone.1.regs.layer, hdone.1.regs.treeReg, hdone.1.regs.leafReg, hdone.1.regs.chainReg,
      hdone.1.regs.inputBase, hdone.1.regs.outputBase⟩, hdone.1.targetReg, hdone.1.count, hdone.1.width, hdone.1.chains⟩,
    fun j => ⟨(hdone.2.1 j.val j.isLt).1, (hdone.2.1 j.val j.isLt).2⟩,
    hdone.2.2.1, ?_, hdone.2.2.2.2⟩
  · simpa only [Nat.add_zero] using hc.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro he
    exact ⟨fun j => ⟨((hdone.2.2.2.1 he).1 j.val j.isLt).1, ((hdone.2.2.2.1 he).1 j.val j.isLt).2⟩,
      (hdone.2.2.2.1 he).2⟩

shrincs_block xmssLeafBranch := symRunAux {} (signSlice 0x1ccc 1) 0x1ccc 1 SymState.init
shrincs_block xmssSkipTest := pathRun {} Images.signImage 0x2368 4 0x1cd0 SymState.init
shrincs_block xmssSkipBranch := symRunAux {} (signSlice 0x2368 1) 0x2368 1 SymState.init
shrincs_block xmssSkipLeaf := pathRun {} Images.signImage 0x1ccc 4 0x236c SymState.init
shrincs_block xmssLeafPrepare := pathRun {} Images.signImage 0x1ce0 8 0x2374 SymState.init
shrincs_block xmssLeafStore := pathRun {} Images.signImage 0x1ee4 25 0x1ec4 hashBases
shrincs_block xmssMergeStart := pathRun {} Images.signImage 0x1f04 10 0x1ee8 hashBases

theorem htLeafCount_le (l : Fin 4) : htN l ≤ 1024 := by
  fin_cases l <;> decide

open private nat_xor_one from ShrincsGolfCandidate.V3.LongSpec

theorem siblingInLayer (l : Fin 4) (lf : Nat) (hl : lf < htN l) : lf ^^^ 1 < htN l := by
  have even : htN l % 2 = 0 := by fin_cases l <;> decide
  rw [nat_xor_one]
  split <;> omega

theorem sibling_ne (lf : Nat) : lf ^^^ 1 ≠ lf := by
  rw [nat_xor_one]
  split <;> omega

private theorem xmssLeafBranch_pc (s : MachineState) (l : Fin 4) (lf : Nat)
    (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hc : s.getReg .x19 = BitVec.ofNat 64 (htN l))
    (hb : lf ≤ htN l) :
    (xmssLeafBranch.res.toState s).pc = if lf < htN l then 0x1cd0 else 0x1ee8 := by
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x19) then (0x1ee8 : Word) else 0x1cd0) = _
  rw [hl, hc]
  have h := (htLeafCount_le l).trans_lt (by decide : 1024 < 2 ^ 64)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt h), word_toNat_of_lt _ h]
  split <;> simp_all

/-- The appended `S_SKIP` test: the main leaf loop skips the level-0 sibling of its target. -/
private theorem xmssSkip_pc (s : MachineState) (lf target : Nat)
    (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (ht : s.getReg .x20 = BitVec.ofNat 64 target)
    (hlf : lf < 4096) (htg : target < 4096) :
    (xmssSkipBranch.res.toState (xmssSkipTest.res.toState s)).pc =
      if lf = target ^^^ 1 then 0x236c else 0x2374 := by
  have hx : (xmssSkipTest.res.toState s).getReg .x5 = BitVec.ofNat 64 (target ^^^ 1) := by
    change s.getReg .x20 ^^^ 1 = _
    rw [ht]
    exact word_xor_ofNat target 1 (htg.trans (by decide)) (by decide)
  have hy : (xmssSkipTest.res.toState s).getReg .x18 = BitVec.ofNat 64 lf := hl
  change (if (xmssSkipTest.res.toState s).getReg .x18 != (xmssSkipTest.res.toState s).getReg .x5
    then (0x2374 : Word) else 0x236c) = _
  rw [hx, hy]
  have hb : target ^^^ 1 < 2 ^ 64 := (Nat.xor_lt_two_pow (htg.trans (by decide)) (by decide))
  by_cases he : lf = target ^^^ 1
  · simp [he]
  · have hne := word_neNat (hlf.trans (by decide)) hb he
    rw [if_neg he, if_pos (bne_iff_ne.mpr hne)]

private theorem xmssSkip_steps (s : MachineState) (hp : s.pc = 0x1cd0) :
    Steps Images.signImage s 3 3 (xmssSkipBranch.res.toState (xmssSkipTest.res.toState s)) :=
  (blockSteps xmssSkipTest hp trivial).trans (signBlockSteps xmssSkipBranch
    (s := xmssSkipTest.res.toState s) (signSlice_code (by decide) (by decide) (by decide))
    ((show (xmssSkipTest.res.toState s).pc = 0x2368 from rfl) ▸ SymState.init_toState _) trivial)

/-- Skip the level-0 sibling of the target leaf; the prepass already stored it. -/
theorem xmssLeafSkip (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word) (lf target : Nat)
    (hs : XmssLeavesReady l tree lf target s) (hli : lf < htN l) (htarget : target < 4096)
    (hskip : lf = target ^^^ 1) :
    ∃ t c, Segment h s t c ∧ c.Fits 6 6 0 0 ∧ XmssLeavesReady l tree (lf + 1) target t ∧
      Frame s t (fun _ => False) := by
  let b := xmssLeafBranch.res.toState s
  let b2 := xmssSkipBranch.res.toState (xmssSkipTest.res.toState b)
  let t := xmssSkipLeaf.res.toState b2
  have hp := (xmssLeafBranch_pc s l lf hs.index hs.count hli.le).trans (if_pos hli)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hlf : lf < 4096 := (hli.trans_le (htLeafCount_le l)).trans (by decide)
  have hp2 : b2.pc = 0x236c :=
    (xmssSkip_pc b lf target hs.index hs.targetReg hlf htarget).trans (if_pos hskip)
  have run : Steps Images.signImage b 5 5 t := (xmssSkip_steps b hp).trans (blockSteps xmssSkipLeaf hp2 trivial)
  refine ⟨t, _, hb.trans (Segment.ordinary h run), by decide,
    ⟨rfl, hs.layer, hs.treeReg, ?_, hs.count, hs.targetReg, hs.width, hs.chains, hs.inputBase, hs.outputBase⟩,
    fun _ _ _ => rfl⟩
  change s.getReg .x18 + 1 = _
  rw [hs.index]
  exact word_addNat lf 1

private theorem xmssLeafStore_steps (s : MachineState) (lf : Nat) (ans : BitVec 256)
    (hp : s.pc = 0x1ec4) (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hb : lf < 1024)
    (hn : MemRoot s 0x2200 ans)
    (hi : s.getReg .x10 = 0x2000) (ho : s.getReg .x12 = 0x2200) :
    let dst := 0x5000 + 16 * lf
    let t := xmssLeafStore.res.toState s
    Steps Images.signImage s 17 20 t ∧ t.pc = 0x1ee4 ∧ t.getReg .x18 = BitVec.ofNat 64 (lf + 1) ∧
      MemNode t dst (loNode ans) ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let dst := 0x5000 + 16 * lf
  let t := xmssLeafStore.res.toState s
  have ha (off : Nat) : (s.getReg .x18 <<< 4) + BitVec.ofNat 64 (0x5000 + off) =
      BitVec.ofNat 64 (dst + off) := by
    rw [hl, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have h0 : (s.getReg .x18 <<< 4) + 0x5000 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x18 <<< 4) + 0x5008 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hlim : dst + 16 ≤ 0x9000 := by unfold dst; omega
  have hobl : xmssLeafStore.res.obligs s := by
    change accessValid ((s.getReg .x18 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x18 <<< 4) + 0x5000) 8 = true
    rw [h8, h0]
    have hmod : dst % 8 = 0 := by unfold dst; omega
    exact ⟨word_access (hlim.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x9000 by omega).trans (by decide)) hmod⟩
  have hincr : t.getReg .x18 = BitVec.ofNat 64 (lf + 1) := by
    change s.getReg .x18 + 1 = _
    rw [hl]
    exact word_addNat lf 1
  refine ⟨hashBasesSteps xmssLeafStore hp hi ho hobl, rfl, hincr, ?_⟩
  apply nodeStore (show dst + 8 < 2 ^ 64 from (show dst + 8 < 0x9000 by omega).trans (by decide))
  intro a
  change (if a = (s.getReg .x18 <<< 4) + 0x5008 then merkleHi (s.getMem 0x2208) (s.getMem 0x2210)
    else if a = (s.getReg .x18 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
  rw [h8, h0, show s.getMem 0x2200 = ans.extractLsb' 0 64 from hn.1,
    show s.getMem 0x2208 = ans.extractLsb' 64 64 from hn.2.1,
    show s.getMem 0x2210 = ans.extractLsb' 128 64 from hn.2.2.1, merkleHelper_hi]
  try rfl

def xmssLeafCost (l : Fin 4) : Cost :=
  ⟨(76 + 60 * (htW l - 1)) * htL l + 732, (208 + 192 * (htW l - 1)) * htL l + 1734,
    htW l * htL l + htCB l, htW l * htL l + 1⟩

def xmssLeafWrites (l : Fin 4) (sig lf target a : Nat) : Prop :=
  wotsRowWrites l lf target sig a ∨ wotsCompressWrites a ∨
    a = 0x5000 + 16 * lf ∨ a = 0x5000 + 16 * lf + 8

def wotsSavedNode (h : Hash) (l : Fin 4) (tree : Word) (seed : Node)
    (leaf : Nat) (digit : Nat → Nat) (i : Fin (htL l)) : Node129 :=
  R2a.Spec.wotsChainF h l leaf i.val tree (R2a.Spec.wotsSkF h seed l tree leaf i.val) 0 (digit i.val)

structure XmssSaved (l : Fin 4) (sig : Nat) (nodes : Fin (htL l) → Node129) (s : MachineState) : Prop where
  low : ∀ i : Fin (htL l), MemNode s (sig + 16 * i.val) (node129To128 (nodes i))
  top : wotsTopWord s l = wotsTopMask nodes

set_option maxRecDepth 8192 in
/-- Construct the current XMSS leaf and, for the target leaf, save its WOTS signature. -/
theorem xmssLeafCore (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree lf target s) (hli : lf < htN l) (htarget : target < 4096)
    (hgo : lf ≠ target ^^^ 1)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hcap : lf = target → ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0)
    (hinit : lf = target → wotsTopWord s l = 0) :
    ∃ t c, Segment h s t c ∧ c.Fits ((xmssLeafCost l).steps - 4) ((xmssLeafCost l).cycles - 4)
        (xmssLeafCost l).blocks (xmssLeafCost l).calls ∧ XmssLeavesReady l tree (lf + 1) target t 0x1ee4 ∧
      MemWord t 0x2200 (R2a.Spec.xmssNodeF h seed l tree 0 lf).1 ∧
      MemNode t (0x5000 + 16 * lf) (R2a.Spec.xmssNodeF h seed l tree 0 lf) ∧
      (lf = target → XmssSaved l sig (wotsSavedNode h l tree seed target digit) t) ∧
      Frame s t (xmssLeafWrites l sig lf target) := by
  let b := xmssLeafBranch.res.toState s
  let b2 := xmssSkipBranch.res.toState (xmssSkipTest.res.toState b)
  let u := xmssLeafPrepare.res.toState b2
  have hp := (xmssLeafBranch_pc s l lf hs.index hs.count hli.le).trans (if_pos hli)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hl := hli.trans_le (htLeafCount_le l)
  have hp2 : b2.pc = 0x2374 :=
    (xmssSkip_pc b lf target hs.index hs.targetReg (hl.trans (by decide)) htarget).trans (if_neg hgo)
  have hu : Segment h b u ⟨8, 8, 0, 0⟩ :=
    Segment.ordinary h ((xmssSkip_steps b hp).trans (blockSteps xmssLeafPrepare hp2 trivial))
  have huel : WotsRowReady l tree lf 0 target u :=
    ⟨rfl, ⟨hs.layer, hs.treeReg, hs.index, rfl, hs.inputBase, hs.outputBase⟩, hs.targetReg, hs.count, hs.width, hs.chains⟩
  have huFrame : Frame s u (fun a => a = 0x24c8) := Frame.of_constant_writes b2 _ _ (by decide +kernel)
  have hd' (i : Nat) (hi : i < htL l) : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) := by
    have := htL_le_23 l
    have hsml : 0x2320 + 8 * i < 0x23d8 := by omega
    exact (huFrame _ (hsml.trans (by decide)) (by omega)).trans (hd i hi)
  have hsml : 0x2410 + 8 * l.val < 0x2430 := by have := l.isLt; omega
  have htInit (he : lf = target) : wotsTopWord u l = 0 :=
    (huFrame _ (hsml.trans (by decide)) (by omega)).trans (hinit he)
  obtain ⟨v, cv, huv, hcv, hpv, hv, hends, hmask, hsav, hfv⟩ :=
    wotsRows h u l tree lf target sig seed digit huel (hl.trans (by decide)) htarget
      (huFrame.node (by decide) (by decide) (by decide) hk) hd' ((huFrame _ (by decide) (by decide)).trans hsg)
      hcap halign hmin hbound rfl htInit
  let ends := fun j : Fin (htL l) => R2a.Spec.wotsChainF h l lf j.val tree
    (R2a.Spec.wotsSkF h seed l tree lf j.val) 0 (htW l - 1)
  let q := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends
  let w := writeHash ((compressResult l).toState v) (h q)
  obtain ⟨cw, hvw, hcw, hpw, hnode, hregs, hfw⟩ :=
    wotsCompress_steps h l lf tree v hpv hv.regs.layer hv.regs.leafReg hv.regs.treeReg (hl.trans (by decide))
      hv.regs.inputBase hv.regs.outputBase hv.chains ends hends hmask
  let t := xmssLeafStore.res.toState w
  have hidx : w.getReg .x18 = BitVec.ofNat 64 lf := (hregs .x18 (by decide)).trans hv.regs.leafReg
  have hwi : w.getReg .x10 = 0x2000 := (hregs .x10 (by decide)).trans hv.regs.inputBase
  have hwo : w.getReg .x12 = 0x2200 := (hregs .x12 (by decide)).trans hv.regs.outputBase
  obtain ⟨hwt, hpt, hti, htn, hft⟩ := xmssLeafStore_steps w lf (h q) hpw hidx hl hnode hwi hwo
  have hwidth : w.getReg .x22 = v.getReg .x22 := by fin_cases l <;> rfl
  have hchains : w.getReg .x23 = v.getReg .x23 := by
    have hh : w.getReg .x23 = BitVec.ofNat 64 (htL l) := by fin_cases l <;> rfl
    exact hh.trans hv.chains.symm
  have hf₁ : Frame s u (xmssLeafWrites l sig lf target) :=
    huFrame.weaken (fun _ hw => Or.inl (Or.inr (Or.inr (Or.inr hw))))
  have hf₂ : Frame u v (xmssLeafWrites l sig lf target) := hfv.weaken (fun _ hw => Or.inl hw)
  have hf₃ : Frame v t (xmssLeafWrites l sig lf target) :=
    (hfw.weaken (fun _ hw => Or.inr (Or.inl hw))).trans (hft.weaken (fun _ hw => Or.inr (Or.inr hw)))
  refine ⟨t, _, (((hb.trans hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    ⟨hpt, (hregs .x8 (by decide)).trans hv.regs.layer, (hregs .x9 (by decide)).trans hv.regs.treeReg, hti,
      (hregs .x19 (by decide)).trans hv.count, (hregs .x20 (by decide)).trans hv.targetReg,
      hwidth.trans hv.width, hchains.trans hv.chains, (show t.getReg .x10 = 0x2000 from rfl),
      (show t.getReg .x12 = 0x2200 from rfl)⟩,
    (hft _ (by decide) (by omega)).trans hnode.1, htn, ?_, (hf₁.trans hf₂).trans hf₃⟩
  · have hbC : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have huC : (⟨8, 8, 0, 0⟩ : Cost).Fits 8 8 0 0 := by decide
    have hwtC : (⟨17, 20, 0, 0⟩ : Cost).Fits 17 20 0 0 := by decide
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ((((hbC.add huC).add hcv).add hcw).add hwtC)
    exact ⟨by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega,
      by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega⟩
  · intro he
    subst target
    obtain ⟨hlo, htop⟩ := hsav rfl
    refine ⟨?_, ?_⟩
    · intro j
      have hj := j.isLt
      have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
      exact hft.node (hb.trans (by decide)) (by omega) (by omega)
        (hfw.node (hb.trans (by decide)) (by unfold wotsCompressWrites; omega)
          (by unfold wotsCompressWrites; omega) (hlo j))
    · exact (hft _ (hsml.trans (by decide)) (by omega)).trans
        ((hfw _ (hsml.trans (by decide)) (by unfold wotsCompressWrites; omega)).trans htop)

shrincs_block leafToRoute := pathRun {} Images.signImage 0x20b4 2 0x1ee4 SymState.init
shrincs_block leafRoute := symRunAux {} (signSlice 0x20b4 2) 0x20b4 2 SymState.init
shrincs_block leafAgain := pathRun {} Images.signImage 0x1ccc 2 0x20bc SymState.init

def routeState (s : MachineState) := leafRoute.res.toState (leafToRoute.res.toState s)

theorem route_steps (s : MachineState) (pc : s.pc = 0x1ee4) :
    Steps Images.signImage s 3 3 (routeState s) := by
  have a := blockSteps leafToRoute pc trivial
  have e : (leafToRoute.res.toState s).pc = 0x20b4 := rfl
  have b := signBlockSteps leafRoute (s := leafToRoute.res.toState s)
    (signSlice_code (by decide) (by decide) (by decide)) (e ▸ SymState.init_toState _) trivial
  exact a.trans b

theorem route_pc (s : MachineState) (target : Nat) (ht : target < 4096)
    (hr : s.getReg .x20 = BitVec.ofNat 64 target) :
    (routeState s).pc = if target = 1024 then 0x20c0 else 0x20bc := by
  change (if s.getReg .x20 == 1024 then _ else _) = _
  rw [hr]
  by_cases eq : target = 1024
  · subst target; rfl
  · have ne := word_neNat (ht.trans (by decide)) (by decide : 1024 < 2^64) eq
    simp [eq,ne,E.eval]

theorem xmssLeaf_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree lf target s) (hli : lf < htN l) (htarget : target < htN l)
    (hgo : lf ≠ target ^^^ 1)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0)
    (hinit : lf = target → wotsTopWord s l = 0) :
    ∃ t c, Segment h s t c ∧ c.Fits (xmssLeafCost l).steps (xmssLeafCost l).cycles
        (xmssLeafCost l).blocks (xmssLeafCost l).calls ∧ XmssLeavesReady l tree (lf + 1) target t ∧
      MemNode t (0x5000 + 16 * lf) (R2a.Spec.xmssNodeF h seed l tree 0 lf) ∧
      (lf = target → XmssSaved l sig (wotsSavedNode h l tree seed target digit) t) ∧
      Frame s t (xmssLeafWrites l sig lf target) := by
  have bound := htarget.trans_le (htLeafCount_le l)
  have short : target < 4096 := by omega
  obtain ⟨u,c,run,cost,ready,_,node,saved,frame⟩ :=
    xmssLeafCore h s l tree lf target sig seed digit hs hli short hgo hk hd hsg (fun _ => hcap) halign hmin
      hbound hinit
  let v := routeState u
  let t := leafAgain.res.toState v
  have pcv : v.pc = 0x20bc := (route_pc u target short ready.targetReg).trans (if_neg (by omega))
  have route : Steps Images.signImage u 4 4 t :=
    (route_steps u ready.pc).trans (blockSteps leafAgain pcv trivial)
  refine ⟨t,_,run.trans (Segment.ordinary h route),?_,⟨rfl,ready.layer,ready.treeReg,ready.index,
    ready.count,ready.targetReg,ready.width,ready.chains,ready.inputBase,ready.outputBase⟩,node,(fun eq => ⟨(saved eq).low,(saved eq).top⟩),frame⟩
  rcases cost with ⟨ks, cs, bs, qs⟩
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [Cost.add, xmssLeafCost] at * <;> omega

def xmssRowsWrites (l : Fin 4) (sig a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x3800 ≤ a ∧ a < 0x3970) ∨
    (0x5000 ≤ a ∧ a < 0x9000) ∨ (sig ≤ a ∧ a < sig + 16 * htL l) ∨
    a = 0x24c8 ∨ a = 0x2410 + 8 * l.val

/-- Construct the XMSS leaf row (all leaves except the stored level-0 sibling of the target) and
prepare its first merge level. -/
theorem xmssLeaves (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree 0 target s) (htarget : target < htN l)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (hcnt : MemWord s 0x2498 (BitVec.ofNat 64 (htL l))) (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0)
    (hinit : wotsTopWord s l = 0)
    (hsib : MemNode s (0x5000 + 16 * (target ^^^ 1)) (R2a.Spec.xmssNodeF h seed l tree 0 (target ^^^ 1))) :
    ∃ t c, Segment h s t c ∧ c.Fits ((xmssLeafCost l).steps * (htN l - 1) + 16)
        ((xmssLeafCost l).cycles * (htN l - 1) + 16)
        ((xmssLeafCost l).blocks * (htN l - 1)) ((xmssLeafCost l).calls * (htN l - 1)) ∧ t.pc = 0x1f04 ∧
      XmssLevelState l tree 1 (htN l) target (sig + 16 * htL l) t ∧
      NodeRow t 0x5000 (htN l) (R2a.Spec.xmssNodeF h seed l tree 0) ∧
      XmssSaved l sig (wotsSavedNode h l tree seed target digit) t ∧ Frame s t (xmssRowsWrites l sig) := by
  let ready := fun lf t => XmssLeavesReady l tree lf target t ∧
    (∀ k, k < htN l → (k < lf ∨ k = target ^^^ 1) →
      MemNode t (0x5000 + 16 * k) (R2a.Spec.xmssNodeF h seed l tree 0 k)) ∧
    (target < lf → XmssSaved l sig (wotsSavedNode h l tree seed target digit) t) ∧
    (lf ≤ target → wotsTopWord t l = 0) ∧ Frame s t (xmssRowsWrites l sig)
  have hn := htLeafCount_le l
  have hL := htL_le_23 l
  have hli := l.isLt
  have htop : 0x2410 + 8 * l.val < 0x2430 := by omega
  let sib := target ^^^ 1
  have hsibN : sib < htN l := siblingInLayer l target htarget
  have hsibT : sib ≠ target := sibling_ne target
  have go (i : Nat) (t : MachineState) (hi : i < htN l) (hne : i ≠ sib) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits (xmssLeafCost l).steps (xmssLeafCost l).cycles
        (xmssLeafCost l).blocks (xmssLeafCost l).calls ∧ ready (i + 1) u := by
    have hk' := ht.2.2.2.2.node (by decide)
      (by unfold xmssRowsWrites; omega) (by unfold xmssRowsWrites; omega) hk
    have hd' (j : Nat) (hj : j < htL l) : MemWord t (0x2320 + 8 * j) (BitVec.ofNat 64 (digit j)) := by
      have hb : 0x2320 + 8 * j < 0x23d8 := by omega
      exact (ht.2.2.2.2 _ (hb.trans (by decide)) (by unfold xmssRowsWrites; omega)).trans (hd j hj)
    have hsg' := (ht.2.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; omega)).trans hsg
    obtain ⟨u, c, hu, hc, hready, hnode, hsave, hf⟩ :=
      xmssLeaf_steps h t l tree i target sig seed digit ht.1 hi htarget hne hk' hd' hsg' hcap halign hmin hbound
        (fun h => ht.2.2.2.1 (h ▸ le_rfl))
    have hi' := hi.trans_le hn
    refine ⟨u, c, hu, hc, hready, ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro k hk hk'
      by_cases he : k = i
      · simpa only [he] using hnode
      · have hb : 0x5000 + 16 * k + 8 < 0x9000 := by omega
        exact hf.node (hb.trans (by decide))
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)
          (ht.2.1 k hk (by omega))
    · intro hbefore
      by_cases he : i = target
      · exact hsave he
      · have hh := ht.2.2.1 (by omega)
        refine ⟨?_, ?_⟩
        · intro j
          have hj := j.isLt
          have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
          apply hf.node (hb.trans (by decide)) _ _ (hh.low j)
          all_goals unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega
        · exact (hf _ (htop.trans (by decide)) (by
            unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)).trans hh.top
    · intro hbefore
      exact (hf _ (htop.trans (by decide)) (by
        unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)).trans
        (ht.2.2.2.1 (by omega))
    · intro a ha
      unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites at ha
      unfold xmssRowsWrites
      omega
  have skip (t : MachineState) (ht : ready sib t) :
      ∃ u c, Segment h t u c ∧ c.Fits 6 6 0 0 ∧ ready (sib + 1) u := by
    obtain ⟨u, c, hu, hc, hready, hf⟩ :=
      xmssLeafSkip h t l tree sib target ht.1 hsibN (htarget.trans_le hn |>.trans (by decide)) rfl
    refine ⟨u, c, hu, hc, hready, ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken (fun _ hw => hw.elim))⟩
    · intro k hk hk'
      have hb : 0x5000 + 16 * k + 8 < 0x9000 := by omega
      exact hf.node (hb.trans (by decide)) (fun hw => hw) (fun hw => hw) (ht.2.1 k hk (by omega))
    · intro hbefore
      have hh := ht.2.2.1 (by omega)
      refine ⟨?_, ?_⟩
      · intro j
        have hj := j.isLt
        have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
        exact hf.node (hb.trans (by decide)) (fun hw => hw) (fun hw => hw) (hh.low j)
      · exact (hf _ (htop.trans (by decide)) (fun hw => hw)).trans hh.top
    · intro hbefore
      exact (hf _ (htop.trans (by decide)) (fun hw => hw)).trans (ht.2.2.2.1 (by omega))
  have hst : ready 0 s :=
    ⟨hs, fun k _ hk => by
      rcases hk with hk | hk
      · exact (Nat.not_lt_zero k hk).elim
      · rw [hk]; exact hsib,
      fun h => (Nat.not_lt_zero _ h).elim, fun _ => hinit, Frame.refl _ _⟩
  obtain ⟨t1, c1, ht1, hc1, hd1⟩ := countedLoop (n := sib) h ready (xmssLeafCost l).steps
    (xmssLeafCost l).cycles (xmssLeafCost l).blocks (xmssLeafCost l).calls
    (fun i t hi ht => go i t (by omega) (by omega) ht) s hst
  obtain ⟨t2, c2, ht2, hc2, hd2⟩ := skip t1 hd1
  obtain ⟨t3, c3, ht3, hc3, hd3⟩ := countedLoop (n := htN l - (sib + 1)) h
    (fun i t => ready (sib + 1 + i) t) (xmssLeafCost l).steps
    (xmssLeafCost l).cycles (xmssLeafCost l).blocks (xmssLeafCost l).calls
    (fun i t hi ht => by
      simpa only [Nat.add_assoc] using go (sib + 1 + i) t (by omega) (by omega) ht) t2 hd2
  have hend : sib + 1 + (htN l - (sib + 1)) = htN l := by omega
  have hdone : ready (htN l) t3 := by
    have hd3' : ready (sib + 1 + (htN l - (sib + 1))) t3 := hd3
    rw [hend] at hd3'
    exact hd3'
  let u := xmssLeafBranch.res.toState t3
  have hpu := (xmssLeafBranch_pc t3 l (htN l) hdone.1.index hdone.1.count le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have hu : Segment h t3 u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := t3)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState t3) trivial)
  let v := xmssMergeStart.res.toState u
  have hv : Segment h u v ⟨7, 7, 0, 0⟩ := Segment.ordinary h (hashBasesSteps xmssMergeStart hpu hdone.1.inputBase hdone.1.outputBase trivial)
  have hd' : v.getReg .x21 = BitVec.ofNat 64 (sig + 16 * htL l) := by
    change t3.getMem 0x24a8#64 + (t3.getMem 0x2498#64 <<< 4) = _
    have hs' := (hdone.2.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; omega)).trans hsg
    have hc' := (hdone.2.2.2.2 0x2498 (by decide) (by unfold xmssRowsWrites; omega)).trans hcnt
    rw [hs', hc', word_shiftNat, word_addNat]
    congr 1
    omega
  have hsav := hdone.2.2.1 htarget
  refine ⟨v, _, (((ht1.trans ht2).trans ht3).trans hu).trans hv, ?_, rfl,
    ⟨hdone.1.layer, hdone.1.treeReg, rfl, hdone.1.count, rfl, rfl,
      hdone.1.targetReg, hd'⟩, fun i hi => ⟨(hdone.2.1 i hi (Or.inl hi)).1, (hdone.2.1 i hi (Or.inl hi)).2⟩,
    ⟨fun i => ⟨(hsav.low i).1, (hsav.low i).2⟩, hsav.top⟩, hdone.2.2.2.2⟩
  have hsplit : sib + (htN l - (sib + 1)) = htN l - 1 := by omega
  have k (x : Nat) : x * sib + x * (htN l - (sib + 1)) = x * (htN l - 1) := by
    rw [← Nat.mul_add, hsplit]
  have k0 := k (xmssLeafCost l).steps
  have k1 := k (xmssLeafCost l).cycles
  have k2 := k (xmssLeafCost l).blocks
  have k3 := k (xmssLeafCost l).calls
  obtain ⟨s1, y1, b1, q1⟩ := hc1
  obtain ⟨s2, y2, b2, q2⟩ := hc2
  obtain ⟨s3, y3, b3, q3⟩ := hc3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [Cost.add] <;> omega

abbrev htSignatureBase (l : Fin 4) : Nat := htSignatureBaseR2a l

theorem htSignature_bounds (l : Fin 4) :
    htSignatureBase l % 8 = 0 ∧ 16 ≤ htSignatureBase l ∧
    htSignatureBase l + 16 * (htL l + htH l) ≤ 0xbe0 := by
  fin_cases l <;> decide

theorem wotsTopMask_encode {k : Nat} (nodes : Fin k → Node129) :
    wotsTopMask nodes = (R2a.Spec.packBits k (fun i => (nodes i).2.2)).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold wotsTopMask R2a.Spec.packBits
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (topSum_lt nodes)]

structure HtLayerStored (l : Fin 4) (sig : R2a.Spec.HtLayerSig l) (s : MachineState) : Prop where
  wots : ∀ j : Fin (htL l), MemNode s (htSignatureBase l + 16 * j.val) (node129To128 (sig.wots j))
  auth : ∀ j : Fin (htH l), MemNode s (htSignatureBase l + 16 * htL l + 16 * j.val) (sig.auth j)
  top : MemWord s (0x2410 + 8 * l.val) ((R2a.Spec.packBits (htL l) (fun i => (sig.wots i).2.2)).setWidth 64)
  counter : MemWord s (0x23e0 + 8 * l.val) (sig.ctr.setWidth 64)

/-- Compressions of a layer's main loop (`N - 1` leaves, the sibling comes from the prepass) and
its `N - 1` merges. -/
def htDetBlocks (l : Fin 4) : Nat := ![667877, 974919, 667877, 394254] l
/-- Hash calls of a layer's main loop and merges. -/
def htDetCalls (l : Fin 4) : Nat := ![665322, 969804, 665322, 391572] l

theorem htBodyCost (l : Fin 4) :
    (xmssLeafCost l).steps * (htN l - 1) + 16 + (33 * htH l + 46 * (htN l - 1) + 2) + 40 ≤ 70000000 ∧
    (xmssLeafCost l).cycles * (htN l - 1) + 16 + (33 * htH l + 178 * (htN l - 1) + 2) + 40 ≤ 250000000 ∧
    (xmssLeafCost l).blocks * (htN l - 1) + (htN l - 1) = htDetBlocks l ∧
    (xmssLeafCost l).calls * (htN l - 1) + (htN l - 1) = htDetCalls l := by
  fin_cases l <;> decide

def layerBodyWrites (l : Fin 4) (a : Nat) : Prop :=
  (htSignatureBase l ≤ a ∧ a < htSignatureBase l + 16 * (htL l + htH l)) ∨
    (0x2000 ≤ a ∧ a < 0x23d8) ∨ a = 0x23e0 + 8 * l.val ∨ a = 0x2410 + 8 * l.val ∨
    a = 0x2480 ∨ a = 0x24c8 ∨ (0x3800 ≤ a ∧ a < 0x3970) ∨ (0x5000 ≤ a ∧ a < 0x9000)

theorem htCtr_ofNat (l : Fin 4) (ctr : Nat) (hc : ctr ≤ htGm l) :
    (BitVec.ofNat (htCtrBits l) ctr).setWidth 64 = BitVec.ofNat 64 ctr := by
  have hb : ctr < 2 ^ htCtrBits l := by
    have := Nat.two_pow_pos (htCtrBits l)
    unfold htGm at hc
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, BitVec.toNat_ofNat]


end ShrincsGolfCandidate.V3.SignHtRefinement
