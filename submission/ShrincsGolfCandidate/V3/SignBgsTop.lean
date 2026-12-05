import ShrincsGolfCandidate.V3.SignCommon

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode

abbrev topScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

def TopRow (s : MachineState) (base count : Nat) (nodes : Nat → Node) : Prop :=
  ∀ i < count, MemNode s (base + 32 * i) (nodes i)

shrincs_block bgsTopBranch := symRunAux {} (signSlice 0x1a1c 1) 0x1a1c 1 SymState.init
shrincs_block bgsTopRequest := pathRun {noAlias := true} Images.signImage 0 27 0x1a20 hashBases
shrincs_block bgsTopStore := pathRun {} Images.signImage 0x1a1c 11 0x1a84 hashBases

structure BgsTopReady (tree : Word) (d p count : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1a1c
  treeReg : s.getReg .x8 = tree
  depthReg : s.getReg .x9 = BitVec.ofNat 64 d
  parent : s.getReg .x21 = BitVec.ofNat 64 p
  countReg : s.getReg .x18 = BitVec.ofNat 64 count
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def bgsTopHeader (d p : Word) : Word := (d <<< 8) ||| 20 ||| (p <<< 12)

private theorem bgsTopHeader_eq (d p : Nat) (hd : d < 4) (hp : p < 8) :
    bgsTopHeader (BitVec.ofNat 64 d) (BitVec.ofNat 64 p) = w0BgsTopMerge d p := by
  have ha : 20 + d * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 20 + d * 2 ^ 8 + p * 2 ^ 12 < 2 ^ 16 := by omega
  change ((BitVec.ofNat 64 d <<< 8) ||| BitVec.ofNat 64 20) ||| (BitVec.ofNat 64 p <<< 12) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 d <<< 8) (BitVec.ofNat 64 20)]
  rw [word_or_shift 20 d 8 (by decide) (ha.trans (by decide)), word_or_shift _ p 12 ha (hb.trans (by decide))]
  unfold w0BgsTopMerge
  rw [Nat.mod_eq_of_lt (hd.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt (hp.trans (by decide : 8 < 64))]
  simp only [Nat.mul_comm d, Nat.mul_comm p]

private theorem bgsTopAddress (s : MachineState) (p shift off : Nat)
    (hp : s.getReg .x21 = BitVec.ofNat 64 p) :
    (s.getReg .x21 <<< shift) + BitVec.ofNat 64 (0x3800 + off) =
      BitVec.ofNat 64 (0x3800 + p * 2 ^ shift + off) := by
  rw [hp, word_shiftNat, word_addNat]
  congr 1
  omega

private theorem bgsTopRequest_obligs {s : MachineState} {p : Nat}
    (hp : s.getReg .x21 = BitVec.ofNat 64 p) (hsmall : p < 8) :
    bgsTopRequest.res.obligs s := by
  have valid (o : Nat) (ho : o ≤ 40) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + o)) 8 = true := by
    rw [bgsTopAddress s p 6 o hp]
    apply word_access
    · change 0x3800 + p * 64 + o + 8 ≤ 16777216
      omega
    · omega
  have separate (o low : Nat) (ho : o ≤ 40) (hlow : low < 0x3800) :
      ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + o)) ≠ BitVec.ofNat 64 low := by
    rw [bgsTopAddress s p 6 o hp]
    have hb : 0x3800 + p * 2 ^ 6 + o < 0x3c00 := by omega
    exact word_neNat (hb.trans (by decide)) (hlow.trans (by decide)) (by omega)
  simp only [bgsTopRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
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

private theorem bgsTopRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsTopRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x21 <<< 6
      ![bgsTopHeader (s.getReg .x9) (s.getReg .x21), s.getReg .x8,
        s.getMem (a + 0x3800), s.getMem (a + 0x3808), s.getMem (a + 0x3820),
        s.getMem (a + 0x3828), 0, 0] i) := by
  fin_cases i <;> rfl

private theorem bgsTopRequest_hash (h : Hash) (tree : Word) (d p : Nat)
    (s : MachineState) (left right : Node) (htree : s.getReg .x8 = tree)
    (hdReg : s.getReg .x9 = BitVec.ofNat 64 d) (hpReg : s.getReg .x21 = BitVec.ofNat 64 p)
    (hd : d < 4) (hsmall : p < 8)
    (hm₀ : MemNode s (0x3800 + 32 * (2 * p)) left)
    (hm₁ : MemNode s (0x3800 + 32 * (2 * p + 1)) right) :
    let pre := bgsTopRequest.res.toState s
    let query := reqBgsTopMerge d p tree left right
    Segment h pre (writeHash pre (h query)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall bgsTopRequest s (bgsTopRequest_obligs hpReg hsmall) rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hu := bgsTopRequest_words s i
    have hword (o : Nat) : (s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + o) =
        BitVec.ofNat 64 (0x3800 + 64 * p + o) := by
      simpa only [Nat.reducePow, Nat.mul_comm 64 p] using bgsTopAddress s p 6 o hpReg
    have he0 : s.getMem ((s.getReg .x21 <<< 6) + 0x3800) = left.1 := by
      change s.getMem ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + 0)) = _
      rw [hword 0, Nat.add_zero, show 64 * p = 32 * (2 * p) by omega]
      exact hm₀.1
    have he1 : s.getMem ((s.getReg .x21 <<< 6) + 0x3808) = left.2 := by
      change s.getMem ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + 8)) = _
      rw [hword 8, show 64 * p = 32 * (2 * p) by omega]
      exact hm₀.2
    have he2 : s.getMem ((s.getReg .x21 <<< 6) + 0x3820) = right.1 := by
      change s.getMem ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + 32)) = _
      rw [hword 32, show 0x3800 + 64 * p + 32 = 0x3800 + 32 * (2 * p + 1) by omega]
      exact hm₁.1
    have he3 : s.getMem ((s.getReg .x21 <<< 6) + 0x3828) = right.2 := by
      change s.getMem ((s.getReg .x21 <<< 6) + BitVec.ofNat 64 (0x3800 + 40)) = _
      rw [hword 40, show 0x3800 + 64 * p + 40 = 0x3800 + 32 * (2 * p + 1) + 8 by omega]
      exact hm₁.2
    dsimp only at hu
    rw [he0, he1, he2, he3, htree, hdReg, hpReg, bgsTopHeader_eq _ _ hd hsmall] at hu
    exact hu

private theorem bgsTopBranch_pc (s : MachineState) (p count : Nat)
    (hp : s.getReg .x21 = BitVec.ofNat 64 p) (hc : s.getReg .x18 = BitVec.ofNat 64 count)
    (hsmall : p ≤ count) (hcount : count ≤ 8) :
    (bgsTopBranch.res.toState s).pc = if p < count then 0x1a20 else 0x1aac := by
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x18) then (0x1aac : Word) else 0x1a20) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsTopStore_mem (s : MachineState) (p : Nat)
    (hp : s.getReg .x21 = BitVec.ofNat 64 p) (hsmall : p < 8) :
    let a := 0x3800 + 32 * p
    let t := bgsTopStore.res.toState s
    bgsTopStore.res.obligs s ∧
      MemNode t a (s.getMem 0x2200, s.getMem 0x2208) ∧
      Frame s t (fun b => b = a ∨ b = a + 8) := by
  let a := 0x3800 + 32 * p
  let t := bgsTopStore.res.toState s
  have ha0 : (s.getReg .x21 <<< 5) + 0x3800 = BitVec.ofNat 64 a := by
    change (s.getReg .x21 <<< 5) + BitVec.ofNat 64 (0x3800 + 0) = _
    exact (bgsTopAddress s p 5 0 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have ha1 : (s.getReg .x21 <<< 5) + 0x3808 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x21 <<< 5) + BitVec.ofNat 64 (0x3800 + 8) = _
    exact (bgsTopAddress s p 5 8 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have hh : a + 16 < 0x3c00 := by dsimp [a]; omega
  have ha_lt : a < 2 ^ 64 := (show a < 0x3c00 by omega).trans (by decide)
  have ha1_lt : a + 8 < 2 ^ 64 := (show a + 8 < 0x3c00 by omega).trans (by decide)
  have hab : a + 16 ≤ MEMORY_BYTES := hh.le.trans (by decide)
  have ha8 : a % 8 = 0 := by dsimp [a]; omega
  have hdiff : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (a + 8) := word_neNat ha_lt ha1_lt (by omega)
  have hmem (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (a + 8) then s.getMem 0x2208
      else if addr = BitVec.ofNat 64 a then s.getMem 0x2200 else s.getMem addr := by
    change (if addr = (s.getReg .x21 <<< 5) + 0x3808 then s.getMem 0x2208
      else if addr = (s.getReg .x21 <<< 5) + 0x3800 then s.getMem 0x2200 else s.getMem addr) = _
    rw [ha0, ha1]
  refine ⟨?_, ?_, ?_⟩
  · change accessValid ((s.getReg .x21 <<< 5) + 0x3808) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 5) + 0x3800) 8 = true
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

private theorem bgsTopStep (h : Hash) (tree : Word) (d p count : Nat) (s : MachineState)
    (hs : BgsTopReady tree d p count s) (hd : d < 4)
    (hp : p < count) (hc : count ≤ 8) (left right : Node)
    (hleft : MemNode s (0x3800 + 32 * (2 * p)) left)
    (hright : MemNode s (0x3800 + 32 * (2 * p + 1)) right) :
    ∃ t c, Segment h s t c ∧ c.Fits 38 167 1 1 ∧ BgsTopReady tree d (p + 1) count t ∧
      MemNode t (0x3800 + 32 * p) (loNode (h (reqBgsTopMerge d p tree left right))) ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      Frame s t (fun a => topScratch a ∨ a = 0x3800 + 32 * p ∨ a = 0x3800 + 32 * p + 8) := by
  let b := bgsTopBranch.res.toState s
  have hbranch : b.pc = 0x1a20 := (bgsTopBranch_pc s p count hs.parent hs.countReg hp.le hc).trans (if_pos hp)
  have h₁ := Segment.ordinary h (signBlockSteps bgsTopBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hsmall := hp.trans_le hc
  have h₂ := Segment.ordinary h (hashBasesSteps bgsTopRequest hbranch hs.inputBase hs.outputBase
    (bgsTopRequest_obligs hs.parent hsmall))
  have h₃ := bgsTopRequest_hash h tree d p b left right
    hs.treeReg hs.depthReg hs.parent
    hd hsmall ⟨hleft.1, hleft.2⟩ ⟨hright.1, hright.2⟩
  let pre := bgsTopRequest.res.toState b
  let ans := h (reqBgsTopMerge d p tree left right)
  let post := writeHash pre ans
  let t := bgsTopStore.res.toState post
  have hp' : post.getReg .x21 = BitVec.ofNat 64 p := hs.parent
  obtain ⟨hobl, hstore, hframe⟩ := bgsTopStore_mem post p hp' hsmall
  have h₄ := Segment.ordinary h (hashBasesSteps bgsTopStore (s := post) (by rfl) (by rfl) (by rfl) hobl)
  have hf₁ : Frame s pre topScratch :=
    Frame.of_constant_writes b bgsTopRequest.res topScratch (by decide +kernel)
  have hf₂ : Frame pre post topScratch := by
    apply Frame.of_hash
    intro j
    change topScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * j.val)).toNat
    fin_cases j <;> decide
  refine ⟨t, _, ((h₁.trans h₂).trans h₃).trans h₄, by decide,
    ⟨rfl, hs.treeReg, hs.depthReg, ?_, hs.countReg, rfl, rfl⟩, ⟨hstore.1, hstore.2⟩, rfl, rfl,
    ((hf₁.trans hf₂).weaken (fun _ hw => Or.inl hw)).trans (hframe.weaken (fun _ hw => Or.inr hw))⟩
  change post.getReg .x21 + 1 = _
  rw [hp']
  exact word_addNat p 1

private theorem bgsTopRow (h : Hash) (tree : Word) (d count : Nat) (s : MachineState)
    (hs : BgsTopReady tree d 0 count s) (hd : d < 4) (hc : count ≤ 8)
    (children : Nat → Node) (hm : TopRow s 0x3800 (2 * count) children) :
    ∃ t c, Segment h s t c ∧ c.Fits (38 * count + 1) (167 * count + 1) count count ∧
      t.pc = 0x1aac ∧ t.getReg .x8 = tree ∧
      t.getReg .x9 = BitVec.ofNat 64 d ∧ t.getReg .x18 = BitVec.ofNat 64 count ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      TopRow t 0x3800 count (fun p => loNode (h (reqBgsTopMerge d p tree (children (2 * p)) (children (2 * p + 1))))) ∧
      Frame s t (fun a => topScratch a ∨ 0x3800 ≤ a ∧ a < 0x3800 + 32 * count) := by
  let parents := fun p => loNode (h (reqBgsTopMerge d p tree (children (2 * p)) (children (2 * p + 1))))
  let writes := fun a => topScratch a ∨ 0x3800 ≤ a ∧ a < 0x3800 + 32 * count
  let inv := fun p t => BgsTopReady tree d p count t ∧ t.getReg .x19 = s.getReg .x19 ∧
    t.getReg .x20 = s.getReg .x20 ∧
    TopRow t 0x3800 (2 * count) (fun j => if j < p then parents j else children j) ∧ Frame s t writes
  have advance (p : Nat) (t : MachineState) (hp : p < count) (ht : inv p t) :
      ∃ u c, Segment h t u c ∧ c.Fits 38 167 1 1 ∧ inv (p + 1) u := by
    have hl := ht.2.2.2.1 (2 * p) (by omega)
    have hr := ht.2.2.2.1 (2 * p + 1) (by omega)
    dsimp only at hl hr
    rw [if_neg (by omega : ¬ 2 * p < p)] at hl
    rw [if_neg (by omega : ¬ 2 * p + 1 < p)] at hr
    obtain ⟨u, c, hu, hc, hready, hn, hi, hdst, hf⟩ := bgsTopStep h tree d p count t ht.1 hd hp ‹count ≤ 8› _ _ hl hr
    refine ⟨u, c, hu, hc, hready, hi.trans ht.2.1, hdst.trans ht.2.2.1, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases h : j = p
      · subst j
        simpa only [if_pos (Nat.lt_succ_self _)] using hn
      · have he : j < p + 1 ↔ j < p := by omega
        simp only [he]
        have hh : 0x3800 + 32 * j + 8 < 0x3c00 := by omega
        exact hf.node (hh.trans (by decide)) (by unfold topScratch; omega) (by unfold topScratch; omega)
          (ht.2.2.2.1 j hj)
    · intro a ha
      rcases ha with ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have init : inv 0 s := ⟨hs, rfl, rfl, by intro j hj; simpa using hm j hj, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hcost, hready⟩ := countedLoop h inv 38 167 1 1 advance s init
  have hf := hready.2.2.2.2
  have hrow (j : Nat) (hj : j < count) := hready.2.2.2.1 j (by omega)
  have hrow' (j : Nat) (hj : j < count) : MemNode t (0x3800 + 32 * j) (parents j) := by
    simpa only [if_pos hj] using hrow j hj
  let u := bgsTopBranch.res.toState t
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h
    (signBlockSteps bgsTopBranch (s := t) (signSlice_code (by decide) (by decide) (by decide))
      (hready.1.pc ▸ SymState.init_toState t) trivial)
  refine ⟨u, _, ht.trans hu, ?_, (bgsTopBranch_pc t count count hready.1.parent hready.1.countReg le_rfl hc).trans
    (if_neg (Nat.lt_irrefl _)), hready.1.treeReg, hready.1.depthReg, hready.1.countReg, hready.1.inputBase,
    hready.1.outputBase, hready.2.1, hready.2.2.1, ?_, hf⟩
  · simpa only [Nat.add_zero, Nat.one_mul] using hcost.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro j hj
    exact ⟨(hrow' j hj).1, (hrow' j hj).2⟩

shrincs_block bgsTopConvert := pathRun {} Images.signImage 0x19ac 4 0x19a0 SymState.init
shrincs_block bgsTopConvBranch := symRunAux {} (signSlice 0x19ac 1) 0x19ac 1 SymState.init
shrincs_block bgsTopConvStep := pathRun {noAlias := true} Images.signImage 0x19ac 12 0x19b0 SymState.init
shrincs_block bgsTopInitial := pathRun {} Images.signImage 0x19ec 7 0x19dc hashBases
shrincs_block bgsTopCapture := pathRun {noAlias := true} Images.signImage 0x1a1c 13 0x19ec SymState.init
shrincs_block bgsTopDoneBranch := symRunAux {} (signSlice 0x1aac 1) 0x1aac 1 SymState.init
shrincs_block bgsTopAdvance := pathRun {} Images.signImage 0x19ec 4 0x1ab0 SymState.init
shrincs_block bgsHtInit := pathRun {} Images.signImage 0x1ae0 18 0x1abc hashBases

private theorem lo63_shift_id (x : BitVec 63) :
    ((x.zeroExtend 64 <<< 1) >>> 1) = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h63 : i < 63
  · simp [h63, hi, show 1 + i < 64 by omega]
  · have hi63 : i = 63 := by omega
    subst hi63
    simp

private theorem topBit64_and_one (b : Fin 3) :
    (topBit64 b &&& 1#64) = BitVec.ofNat 64 (b.val % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, topBit64_toNat, show (1#64 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private structure ConvReady (tree : Word) (roots : Nat → Node129) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x19ac
  ptr : s.getReg .x5 = BitVec.ofNat 64 (0x3800 + 32 * i)
  rem : s.getReg .x6 = BitVec.ofNat 64 (16 - i)
  treeReg : s.getReg .x8 = tree
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  done : ∀ j < i, MemNode s (0x3800 + 32 * j) (node129RootTo128 (roots j))
  todo : ∀ j, i ≤ j → j < 16 → MemNode129 s (0x3800 + 32 * j) (roots j)

private theorem bgsTopConvBranch_pc (s : MachineState) (i : Nat) (hi : i ≤ 16)
    (hr : s.getReg .x6 = BitVec.ofNat 64 (16 - i)) :
    (bgsTopConvBranch.res.toState s).pc = if i < 16 then 0x19b0 else 0x19dc := by
  change (if s.getReg .x6 == 0#64 then (0x19dc : Word) else 0x19b0) = _
  rw [hr]
  by_cases hlt : i < 16
  · have hne : BitVec.ofNat 64 (16 - i) ≠ 0#64 :=
      word_neNat ((show 16 - i ≤ 16 by omega).trans_lt (by decide)) (by decide) (by omega)
    simp [hlt, hne]
  · have he : i = 16 := by omega
    subst i
    rfl

private theorem bgsTopConvStep_run (h : Hash) (tree : Word) (roots : Nat → Node129) (i : Nat)
    (hi : i < 16) (s : MachineState) (hs : ConvReady tree roots i s) :
    ∃ t c, Segment h s t c ∧ c.Fits 12 12 0 0 ∧ ConvReady tree roots (i + 1) t ∧
      Frame s t (fun a => 0x3800 ≤ a ∧ a < 0x3c00) := by
  let u := bgsTopConvBranch.res.toState s
  have hu : Segment h s u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsTopConvBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hpu : u.pc = 0x19b0 := (bgsTopConvBranch_pc s i hi.le hs.rem).trans (if_pos hi)
  have hp5 : u.getReg .x5 = BitVec.ofNat 64 (0x3800 + 32 * i) := hs.ptr
  have haddr8 : u.getReg .x5 + 8#64 = BitVec.ofNat 64 (0x3800 + 32 * i + 8) := by
    rw [hp5]; exact word_addNat (0x3800 + 32 * i) 8
  have haddr16 : u.getReg .x5 + 16#64 = BitVec.ofNat 64 (0x3800 + 32 * i + 16) := by
    rw [hp5]; exact word_addNat (0x3800 + 32 * i) 16
  have hobl : bgsTopConvStep.res.obligs u := by
    simp only [bgsTopConvStep.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [haddr8, haddr16]
    exact ⟨word_access (by unfold MEMORY_BYTES; omega) (by omega),
      word_access (by unfold MEMORY_BYTES; omega) (by omega)⟩
  let t := bgsTopConvStep.res.toState u
  have ht : Segment h u t ⟨11, 11, 0, 0⟩ := Segment.ordinary h (blockSteps bgsTopConvStep hpu hobl)
  have hptr : t.getReg .x5 = BitVec.ofNat 64 (0x3800 + 32 * (i + 1)) := by
    change u.getReg .x5 + 32#64 = _
    rw [hp5, word_addNat, show 0x3800 + 32 * i + 32 = 0x3800 + 32 * (i + 1) by omega]
  have hrem : t.getReg .x6 = BitVec.ofNat 64 (16 - (i + 1)) := by
    change u.getReg .x6 + (-1 : Word) = _
    rw [show u.getReg .x6 = BitVec.ofNat 64 (16 - i) from hs.rem]
    have he : 16 - i = (16 - (i + 1)) + 1 := by omega
    rw [he, ← word_addNat, add_assoc, show (1#64 + (-1 : Word)) = 0 by decide, add_zero]
  have hwrite : MemWord t (0x3800 + 32 * i + 8) (node129RootTo128 (roots i)).2 := by
    change (if BitVec.ofNat 64 (0x3800 + 32 * i + 8) = u.getReg .x5 + 8#64 then
      ((u.getMem (u.getReg .x5 + 8#64) <<< 1) >>> 1) |||
        ((u.getMem (u.getReg .x5 + 16#64) &&& 1#64) <<< 63)
      else u.getMem (BitVec.ofNat 64 (0x3800 + 32 * i + 8))) = _
    have hnd := hs.todo i le_rfl hi
    rw [haddr8, if_pos rfl, haddr16, show u.getMem (BitVec.ofNat 64 (0x3800 + 32 * i + 8)) = _ from hnd.2.1,
      show u.getMem (BitVec.ofNat 64 (0x3800 + 32 * i + 16)) = _ from hnd.2.2,
      lo63_shift_id, topBit64_and_one]
    rfl
  have hframeExact : Frame s t (fun a => a = 0x3800 + 32 * i + 8) := by
    apply Frame.of_result u bgsTopConvStep.res
    intro p hp
    have hp1 : p.1 = ⟨some (.reg .x5), 8⟩ := by
      simp only [bgsTopConvStep.res, List.mem_singleton] at hp
      exact congrArg Prod.fst hp
    rw [hp1]
    change (u.getReg .x5 + 8#64).toNat = _
    rw [haddr8, word_toNat_of_lt _ (by omega)]
  have hframe : Frame s t (fun a => 0x3800 ≤ a ∧ a < 0x3c00) :=
    hframeExact.weaken (fun a ha => by subst ha; omega)
  refine ⟨t, _, hu.trans ht, by decide, ⟨rfl, hptr, hrem, hs.treeReg, hs.inputBase, hs.outputBase, ?_, ?_⟩, hframe⟩
  · intro j hj
    by_cases he : j = i
    · subst j
      have hlo : MemWord t (0x3800 + 32 * i) (node129RootTo128 (roots i)).1 :=
        (hframeExact _ (by omega) (by omega)).trans (hs.todo i le_rfl hi).1
      exact ⟨hlo, hwrite⟩
    · have hb : 0x3800 + 32 * j + 8 < 0x3c00 := by omega
      exact hframeExact.node (hb.trans (by decide)) (by omega) (by omega) (hs.done j (by omega))
  · intro j hlo hhi
    have hb : 0x3800 + 32 * j + 16 < 0x3c00 := by omega
    exact hframeExact.node129 (hb.trans (by decide)) (by omega) (by omega) (by omega)
      (hs.todo j (by omega) hhi)

private theorem bgsTopConvert_run (h : Hash) (tree : Word) (roots : Nat → Node129)
    (s : MachineState) (hp : s.pc = 0x19a0) (htree : s.getReg .x8 = tree)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hrow : NodeRow129 s 0x3800 16 roots) :
    ∃ t c, Segment h s t c ∧ c.Fits 196 196 0 0 ∧ t.pc = 0x19dc ∧
      t.getReg .x8 = tree ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      TopRow t 0x3800 16 (fun i => node129RootTo128 (roots i)) ∧
      Frame s t (fun a => 0x3800 ≤ a ∧ a < 0x3c00) := by
  let u := bgsTopConvert.res.toState s
  have hu : Segment h s u ⟨3, 3, 0, 0⟩ := Segment.ordinary h (blockSteps bgsTopConvert hp trivial)
  let inv := fun i v => ConvReady tree roots i v ∧ Frame s v (fun a => 0x3800 ≤ a ∧ a < 0x3c00)
  have advance (i : Nat) (v : MachineState) (hlt : i < 16) (hv : inv i v) :
      ∃ w c, Segment h v w c ∧ c.Fits 12 12 0 0 ∧ inv (i + 1) w := by
    obtain ⟨w, c, hw, hc, hr, hf⟩ := bgsTopConvStep_run h tree roots i hlt v hv.1
    exact ⟨w, c, hw, hc, hr, hv.2.trans hf⟩
  have hinit : inv 0 u :=
    ⟨⟨rfl, rfl, rfl, htree, hi, ho, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun j _ hj => hrow j hj⟩,
      Frame.refl _ _⟩
  obtain ⟨v, c, hv, hc, hdone, hf⟩ := countedLoop h inv 12 12 0 0 advance u hinit
  let t := bgsTopConvBranch.res.toState v
  have ht : Segment h v t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsTopConvBranch (s := v)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.pc ▸ SymState.init_toState v) trivial)
  have hpt : t.pc = 0x19dc := (bgsTopConvBranch_pc v 16 le_rfl hdone.rem).trans (if_neg (Nat.lt_irrefl _))
  refine ⟨t, _, (hu.trans hv).trans ht, ?_, hpt, hdone.treeReg, hdone.inputBase, hdone.outputBase,
    hdone.done, hf⟩
  obtain ⟨h0, h1, h2, h3⟩ := hc
  exact ⟨by change 3 + c.steps + 1 ≤ _; omega, by change 3 + c.cycles + 1 ≤ _; omega,
    by simpa only [Cost.add, Nat.add_zero, Nat.zero_add, Nat.zero_mul] using h2,
    by simpa only [Cost.add, Nat.add_zero, Nat.zero_add, Nat.zero_mul] using h3⟩

/-- Save the sibling for this BGS owner-tree level and initialize the parent index. -/
theorem bgsTopCapture_steps (s : MachineState) (idx dst : Nat) (node : Node)
    (hp : s.pc = 0x19ec) (hi : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hd : s.getReg .x20 = BitVec.ofNat 64 dst) (hidx : idx < 16)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 208)
    (hm : MemNode s (0x3800 + 32 * (idx ^^^ 1)) node) :
    let t := bgsTopCapture.res.toState s
    Steps Images.signImage s 12 12 t ∧ t.pc = 0x1a1c ∧
      t.getReg .x19 = BitVec.ofNat 64 (idx / 2) ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst + 16) ∧
      t.getReg .x21 = 0 ∧ MemNode t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let t := bgsTopCapture.res.toState s
  let a := 0x3800 + 32 * (idx ^^^ 1)
  have hsib : idx ^^^ 1 < 16 := sibling_lt (k := 3) hidx
  have haBound : a + 8 < 0x3c00 := by dsimp [a]; omega
  have hdBound : dst + 8 < 2 ^ 64 :=
    (show dst + 8 < 208 by omega).trans (by decide)
  have hd0 : dst < 2 ^ 64 := (show dst ≤ dst + 8 by omega).trans_lt hdBound
  have ha0 : a < 2 ^ 64 := (show a < 0x3c00 by omega).trans (by decide)
  have ha1 : a + 8 < 2 ^ 64 := haBound.trans (by decide)
  have hload0 :
      ((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3800 = BitVec.ofNat 64 a := by
    change ((s.getReg .x19 ^^^ BitVec.ofNat 64 1) <<< 5) + BitVec.ofNat 64 0x3800 = _
    rw [hi, word_xor_ofNat _ _ (hidx.trans (by decide)) (by decide), word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hload1 :
      ((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3808 = BitVec.ofNat 64 (a + 8) := by
    change ((s.getReg .x19 ^^^ BitVec.ofNat 64 1) <<< 5) + BitVec.ofNat 64 0x3808 = _
    rw [hi, word_xor_ofNat _ _ (hidx.trans (by decide)) (by decide), word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hdst1 : s.getReg .x20 + 8 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd]
    exact word_addNat dst 8
  have hvalidDst0 : accessValid (s.getReg .x20) 8 = true := by
    rw [hd]
    exact word_access ((show dst + 8 ≤ 208 by omega).trans (by decide)) halign
  have hvalidDst1 : accessValid (s.getReg .x20 + 8) 8 = true := by
    rw [hdst1]
    exact word_access (hbound.trans (by decide)) (by omega)
  have hvalidLoad0 : accessValid (((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3800) 8 = true := by
    rw [hload0]
    exact word_access (haBound.le.trans (by decide)) (by dsimp [a]; omega)
  have hvalidLoad1 : accessValid (((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3808) 8 = true := by
    rw [hload1]
    apply word_access
    · have h : a + 16 ≤ 0x3c00 := by dsimp [a]; omega
      exact h.trans (by decide)
    · dsimp [a]
      omega
  have hne :
      ((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3808 ≠ s.getReg .x20 := by
    rw [hload1, hd]
    exact word_neNat ha1 hd0 (by dsimp [a]; omega)
  have hdz : s.getReg .x20 + 0#64 = s.getReg .x20 := add_zero _
  have hobl : bgsTopCapture.res.obligs s := by
    simp only [bgsTopCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨hvalidDst1, ?_, hvalidLoad1, ?_, hvalidLoad0⟩
    · rw [hdz]
      change ((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3808 ≠ s.getReg .x20
      exact hne
    · rw [hdz]
      exact hvalidDst0
  have hword (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (dst + 8) then node.2
      else if addr = BitVec.ofNat 64 dst then node.1 else s.getMem addr := by
    change (if addr = s.getReg .x20 + 8 then s.getMem (((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3808)
      else if addr = s.getReg .x20 + 0#64 then s.getMem (((s.getReg .x19 ^^^ (1 : Word)) <<< 5) + 0x3800)
      else s.getMem addr) = _
    rw [hdz, hdst1, hd, hload1, hload0, show s.getMem (BitVec.ofNat 64 a) = _ from hm.1,
      show s.getMem (BitVec.ofNat 64 (a + 8)) = _ from hm.2]
  refine ⟨blockSteps bgsTopCapture hp hobl, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · change s.getReg .x19 >>> 1 = _
    rw [hi]
    exact word_ushift_ofNat idx 1 (hidx.trans (by decide))
  · change s.getReg .x20 + 16 = _
    rw [hd]
    exact word_addNat dst 16
  · constructor
    · change t.getMem (BitVec.ofNat 64 dst) = node.1
      rw [hword, if_neg (word_neNat hd0 hdBound (by omega)), if_pos rfl]
    · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2
      rw [hword, if_pos rfl]
  · intro j hj hnot
    rw [hword, if_neg (word_neNat hj hdBound (fun h => hnot (Or.inr h))),
      if_neg (word_neNat hj hd0 (fun h => hnot (Or.inl h)))]

structure BgsTopState (tree : Word) (d count idx dst : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x19ec
  treeReg : s.getReg .x8 = tree
  depthReg : s.getReg .x9 = BitVec.ofNat 64 d
  countReg : s.getReg .x18 = BitVec.ofNat 64 count
  indexReg : s.getReg .x19 = BitVec.ofNat 64 idx
  sigPtr : s.getReg .x20 = BitVec.ofNat 64 dst
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private theorem bgsTopDoneBranch_pc (s : MachineState) (d : Fin 4) (hd : s.getReg .x9 = BitVec.ofNat 64 d.val) :
    (bgsTopDoneBranch.res.toState s).pc = if d.val = 0 then 0x1abc else 0x1ab0 := by
  change (if s.getReg .x9 == 0 then (0x1abc : Word) else 0x1ab0) = _
  rw [hd]
  fin_cases d <;> rfl

private def topLevelWrites (dst a : Nat) : Prop :=
  topScratch a ∨ (0x3800 ≤ a ∧ a < 0x3c00) ∨ a = dst ∨ a = dst + 8

set_option maxRecDepth 8192 in
private theorem bgsTopLevel (h : Hash) (s : MachineState) (seed : Node) (tree : Word)
    (d : Fin 4) (count idx dst : Nat) (hs : BgsTopState tree d.val count idx dst s)
    (hc : count ≤ 8) (hi : idx < 16) (hsib : idx ^^^ 1 < 2 * count)
    (ha : dst % 8 = 0) (hb : dst + 16 ≤ 208)
    (hrow : TopRow s 0x3800 (2 * count) (Spec.bgsTopNodeF h seed tree (d.val + 1))) :
    ∃ t c, Segment h s t c ∧ c.Fits (38 * count + 17) (167 * count + 17) count count ∧
      (if d.val = 0 then t.pc = 0x1abc else BgsTopState tree (d.val - 1) (count / 2) (idx / 2) (dst + 16) t) ∧
      t.getReg .x8 = tree ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      TopRow t 0x3800 count (Spec.bgsTopNodeF h seed tree d.val) ∧
      MemNode t dst (Spec.bgsTopNodeF h seed tree (d.val + 1) (idx ^^^ 1)) ∧
      Frame s t (topLevelWrites dst) := by
  let u := bgsTopCapture.res.toState s
  let node := Spec.bgsTopNodeF h seed tree (d.val + 1)
  obtain ⟨hu, hpu, hix, hdst, hpa, hsib', hf⟩ := bgsTopCapture_steps s idx dst (node (idx ^^^ 1))
    hs.pc hs.indexReg hs.sigPtr hi ha hb (hrow _ hsib)
  have hready : BgsTopReady tree d.val 0 count u := ⟨hpu, hs.treeReg, hs.depthReg, hpa, hs.countReg, hs.inputBase, hs.outputBase⟩
  have hurow : TopRow u 0x3800 (2 * count) node := by
    intro j hj
    have hb' : 0x3800 + 32 * j + 8 < 2 ^ 64 := (show 0x3800 + 32 * j + 8 < 0x3c00 by omega).trans (by decide)
    exact hf.node hb' (by omega) (by omega) (hrow j hj)
  obtain ⟨v, cv, huv, hcv, hvpc, htree, hdep, hcnt, hib, hob, hvix, hvdst, hvrow, hfv⟩ :=
    bgsTopRow h tree d.val count u hready d.isLt hc node hurow
  have hrow' : TopRow v 0x3800 count (Spec.bgsTopNodeF h seed tree d.val) := by
    intro j hj
    have hd := d.isLt
    rw [Spec.bgsTopNodeF]
    · simpa only [hd, ↓reduceIte] using hvrow j hj
    all_goals omega
  have hslot : dst + 8 < 2 ^ 64 := (show dst + 8 < 208 by omega).trans (by decide)
  have hsave := hfv.node hslot (by unfold topScratch; omega) (by unfold topScratch; omega) hsib'
  have hframe : Frame s v (topLevelWrites dst) := by
    apply (hf.weaken (fun _ hw => Or.inr (Or.inr hw))).trans (hfv.weaken ?_)
    intro a ha
    rcases ha with hw | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inl ⟨hw.1, by omega⟩)
  let w := bgsTopDoneBranch.res.toState v
  have hvw : Segment h v w ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsTopDoneBranch (s := v)
    (signSlice_code (by decide) (by decide) (by decide)) (hvpc ▸ SymState.init_toState v) trivial)
  have hwp := bgsTopDoneBranch_pc v d hdep
  have hw := (Segment.ordinary h hu).trans (huv.trans hvw)
  have ⟨h0, h1, h2, h3⟩ := hcv
  by_cases hz : d.val = 0
  · refine ⟨w, _, hw, ?_, by rw [if_pos hz]; exact hwp.trans (if_pos hz), htree, hib, hob,
      fun j hj => ⟨(hrow' j hj).1, (hrow' j hj).2⟩, ⟨hsave.1, hsave.2⟩, hframe⟩
    exact ⟨by change 12 + (cv.steps + 1) ≤ _; omega, by change 12 + (cv.cycles + 1) ≤ _; omega,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] using h2,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] using h3⟩
  · let t := bgsTopAdvance.res.toState w
    have ht := Segment.ordinary h (blockSteps bgsTopAdvance (hwp.trans (if_neg hz)) trivial)
    have hdReg : t.getReg .x9 = BitVec.ofNat 64 (d.val - 1) := by
      change v.getReg .x9 + (-1 : Word) = _
      rw [hdep]
      fin_cases d <;> first | rfl | exact False.elim (hz rfl)
    have hcReg : t.getReg .x18 = BitVec.ofNat 64 (count / 2) := by
      change v.getReg .x18 >>> 1 = _
      rw [hcnt]
      exact word_ushift_ofNat count 1 (hc.trans_lt (by decide))
    refine ⟨t, _, hw.trans ht, ?_, ?_, htree, hib, hob, fun j hj => ⟨(hrow' j hj).1, (hrow' j hj).2⟩,
      ⟨hsave.1, hsave.2⟩, hframe⟩
    · exact ⟨by change 12 + (cv.steps + 1) + 3 ≤ _; omega, by change 12 + (cv.cycles + 1) + 3 ≤ _; omega,
        by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] using h2,
        by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] using h3⟩
    · rw [if_neg hz]
      exact ⟨rfl, htree, hdReg, hcReg, hvix.trans hix, hvdst.trans hdst, hib, hob⟩

private def topFoldWrites (d a : Nat) : Prop :=
  topScratch a ∨ (0x3800 ≤ a ∧ a < 0x3c00) ∨ (144 + 16 * (3 - d) ≤ a ∧ a < 208)

/-- Fold the tree over the 16 round-zero owners and save its authentication nodes. -/
theorem bgsTopFold (h : Hash) (seed : Node) (tree : Word) (target : Fin 16) :
    ∀ (d : Nat) (_hd : d < 4) (s : MachineState),
    BgsTopState tree d (2 ^ d) (target.val / 2 ^ (3 - d)) (144 + 16 * (3 - d)) s →
    TopRow s 0x3800 (2 * 2 ^ d) (Spec.bgsTopNodeF h seed tree (d + 1)) →
    let n := 2 ^ (d + 1) - 1
    ∃ t c, Segment h s t c ∧ c.Fits (38 * n + 17 * (d + 1)) (167 * n + 17 * (d + 1)) n n ∧
      t.pc = 0x1abc ∧ t.getReg .x8 = tree ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      MemNode t 0x3800 (Spec.bgsRootF h seed tree) ∧
      (∀ j : Fin 4, 3 - j.val ≤ d → MemNode t (144 + 16 * j.val) (Spec.bgsSignUPathF h seed tree target.val j)) ∧
      Frame s t (topFoldWrites d) := by
  have hidx (d : Nat) (hd : d < 4) : target.val / 2 ^ (3 - d) < 2 ^ (d + 1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← pow_add, show d + 1 + (3 - d) = 4 by omega]
    exact target.isLt
  have hcount (d : Nat) (hd : d < 4) : 2 ^ d ≤ 8 := Nat.pow_le_pow_right (by decide) (show d ≤ 3 by omega)
  have hsib (d : Nat) (hd : d < 4) : (target.val / 2 ^ (3 - d)) ^^^ 1 < 2 * 2 ^ d := by
    rw [Nat.mul_comm, ← pow_succ]
    exact sibling_lt (hidx d hd)
  have hframe (d : Nat) (hd : d < 4) {s t : MachineState} (hf : Frame s t (topLevelWrites (144 + 16 * (3 - d)))) :
      Frame s t (topFoldWrites d) := hf.weaken (fun a ha => by unfold topLevelWrites topFoldWrites at *; omega)
  intro d
  induction d with
  | zero =>
    intro hd s hs hrow
    obtain ⟨t, c, ht, hc, hp, htree, hi, ho, hm, hsave, hf⟩ := bgsTopLevel h s seed tree ⟨0, hd⟩ 1
      (target.val / 2 ^ 3) 192 hs (by decide) ((Nat.div_le_self _ _).trans_lt target.isLt) (hsib 0 hd) (by decide) (by decide) hrow
    refine ⟨t, c, ht, hc, hp, htree, hi, ho, hm 0 (by decide), ?_, hframe 0 hd hf⟩
    intro j hj
    have he : j = 3 := Fin.ext (by have := j.isLt; omega)
    subst j
    exact hsave
  | succ d ih =>
    intro hd s hs hrow
    let dst := 144 + 16 * (3 - (d + 1))
    let idx := target.val / 2 ^ (3 - (d + 1))
    obtain ⟨u, ca, hu, hca, hp, htree, hi, ho, hm, hsave, hf⟩ := bgsTopLevel h s seed tree ⟨d + 1, hd⟩
      (2 ^ (d + 1)) idx dst hs (hcount _ hd) ((Nat.div_le_self _ _).trans_lt target.isLt) (hsib _ hd)
      (by unfold dst; omega) (by unfold dst; omega) hrow
    have hnext : BgsTopState tree d (2 ^ d) (target.val / 2 ^ (3 - d)) (144 + 16 * (3 - d)) u := by
      have hx : idx / 2 = target.val / 2 ^ (3 - d) := by
        unfold idx
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show 3 - (d + 1) + 1 = 3 - d by omega]
      have hy : dst + 16 = 144 + 16 * (3 - d) := by unfold dst; omega
      have hz : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ]; omega
      simpa only [Fin.val_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hx, hy, hz] using hp
    have hurow : TopRow u 0x3800 (2 * 2 ^ d) (Spec.bgsTopNodeF h seed tree (d + 1)) := by
      intro j hj
      apply hm j
      rw [pow_succ, Nat.mul_comm]
      exact hj
    obtain ⟨t, cb, ht, hcb, hpc, htree', hti, hto, hroot, hpath, hft⟩ := ih (by omega) u hnext hurow
    refine ⟨t, _, hu.trans ht, ?_, hpc, htree', hti, hto, hroot, ?_, ?_⟩
    · obtain ⟨h0, h1, h2, h3⟩ := hca
      obtain ⟨h4, h5, h6, h7⟩ := hcb
      have hn : 2 ^ (d + 1) + (2 ^ (d + 1) - 1) = 2 ^ (d + 1 + 1) - 1 := by
        have := Nat.two_pow_pos (d + 1)
        rw [pow_succ]
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [Cost.add]; rw [← hn, Nat.mul_add, Nat.mul_succ]; omega
      · dsimp only [Cost.add]; rw [← hn, Nat.mul_add, Nat.mul_succ]; omega
      · simpa only [Cost.add, h2, h6] using hn
      · simpa only [Cost.add, h3, h7] using hn
    · intro j hj
      have hj' := j.isLt
      by_cases he : 3 - j.val = d + 1
      · have hb : 144 + 16 * j.val + 8 < 2 ^ 64 := (show 144 + 16 * j.val + 8 < 208 by omega).trans (by decide)
        have hindex : j.val = 3 - (d + 1) := by omega
        apply hft.node hb (by unfold topFoldWrites topScratch; omega) (by unfold topFoldWrites topScratch; omega)
        have hdepth : 3 - (3 - (d + 1)) = d + 1 := by omega
        simpa only [Spec.bgsSignUPathF, hindex, hdepth, dst, idx, Fin.val_mk] using hsave
      · exact hpath j (by omega)
    · exact (hframe (d + 1) hd hf).trans (hft.weaken (fun a ha => by unfold topFoldWrites at *; omega))

abbrev bgsTopStageWrites (a : Nat) : Prop :=
  topScratch a ∨ (0x3800 ≤ a ∧ a < 0x3c00) ∨ (144 ≤ a ∧ a < 208) ∨
    a = 0x2240 ∨ a = 0x2248 ∨ a = 0x2478 ∨ a = 0x2480

theorem bgsTopStage (h : Hash) (s : MachineState) (seed : Node) (dec : HMsgDecoded)
    (hs : s.pc = 0x19a0) (htree : s.getReg .x8 = BitVec.ofNat 64 dec.treeIdx.val)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (htr : MemWord s 0x2440 (BitVec.ofNat 64 dec.treeIdx.val))
    (hix : MemWord s 0x2448 (BitVec.ofNat 64 dec.uIdx.val))
    (hrow : NodeRow129 s 0x3800 16 (Spec.bgsRoundRootF h seed (BitVec.ofNat 64 dec.treeIdx.val) 0)) :
    ∃ t c, Segment h s t c ∧ c.Fits 900 2900 15 15 ∧ t.pc = 0x1ae0 ∧
      MemWord t 0x2480 0 ∧ MemWord t 0x2478 (BitVec.ofNat 64 dec.treeIdx.val) ∧
      MemNode t 0x2240 (Spec.bgsRootF h seed (BitVec.ofNat 64 dec.treeIdx.val)) ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      (∀ j : Fin 4, MemNode t (144 + 16 * j.val)
        (Spec.bgsSignUPathF h seed (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val j)) ∧ Frame s t bgsTopStageWrites := by
  let tree := BitVec.ofNat 64 dec.treeIdx.val
  obtain ⟨c0, cc0, hc0, hcc0, hpc0, htree0, hi0, ho0, hconv, hfc0⟩ :=
    bgsTopConvert_run h tree (Spec.bgsRoundRootF h seed tree 0) s hs htree hi ho hrow
  let u := bgsTopInitial.res.toState c0
  have hu : Segment h c0 u ⟨4, 4, 0, 0⟩ := Segment.ordinary h (hashBasesSteps bgsTopInitial hpc0 (by first | assumption | exact hs.inputBase | exact hru.inputBase | exact hi | exact hin) (by first | assumption | exact hs.outputBase | exact hru.outputBase | exact ho | exact hout) trivial)
  have hix0 : MemWord c0 0x2448 (BitVec.ofNat 64 dec.uIdx.val) :=
    (hfc0 0x2448 (by decide) (by decide)).trans hix
  have htr0 : MemWord c0 0x2440 tree :=
    (hfc0 0x2440 (by decide) (by decide)).trans htr
  have hready : BgsTopState tree 3 8 dec.uIdx.val 144 u := ⟨rfl, htree0, rfl, rfl, hix0, rfl, rfl, rfl⟩
  have hstart : TopRow u 0x3800 16 (Spec.bgsTopNodeF h seed tree 4) := by
    intro i hii
    rw [Spec.bgsTopNodeF]
    exact hconv i hii
  obtain ⟨v, cv, huv, hc, hp, _, hvi, hvo, hroot, hpath, hf⟩ :=
    bgsTopFold h seed tree dec.uIdx 3 (by decide) u (by simpa only [Nat.reducePow, Nat.reduceSub, Nat.div_one, Nat.mul_zero, Nat.add_zero] using hready) hstart
  let t := bgsHtInit.res.toState v
  have ht : Segment h v t ⟨9, 9, 0, 0⟩ := Segment.ordinary h (hashBasesSteps bgsHtInit hp (by first | assumption | exact hs.inputBase | exact hru.inputBase | exact hi | exact hin) (by first | assumption | exact hs.outputBase | exact hru.outputBase | exact ho | exact hout) trivial)
  have hft : Frame v t (fun a => a = 0x2240 ∨ a = 0x2248 ∨ a = 0x2478 ∨ a = 0x2480) :=
    Frame.of_constant_writes v _ _ (by decide +kernel)
  have hf_all : Frame s v (fun a => topFoldWrites 3 a) :=
    (hfc0.weaken (fun a hw => Or.inr (Or.inl hw))).trans (hf.weaken (fun a hw => hw))
  have hframe : Frame s t bgsTopStageWrites :=
    (hf_all.weaken (fun a hw => by unfold topFoldWrites bgsTopStageWrites at *; omega)).trans
      (hft.weaken (fun a hw => by unfold bgsTopStageWrites; omega))
  have hpt : MemWord t 0x2478 tree :=
    (hf 0x2440 (by decide) (by unfold topFoldWrites; decide)).trans htr0
  refine ⟨t, _, ((hc0.trans hu).trans huv).trans ht, ?_, rfl, rfl, hpt, ⟨hroot.1, hroot.2⟩, rfl, rfl, ?_, hframe⟩
  · obtain ⟨ha, hb, h2, h3⟩ := hcc0
    obtain ⟨h0, h1, h4, h5⟩ := hc
    exact ⟨by change cc0.steps + 4 + cv.steps + 9 ≤ _; omega, by change cc0.cycles + 4 + cv.cycles + 9 ≤ _; omega,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, h2] using h4,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, h3] using h5⟩
  · intro j
    have hh := j.isLt
    have hb : 144 + 16 * j.val + 8 < 208 := by omega
    exact hft.node (hb.trans (by decide)) (by omega) (by omega) (hpath j (by omega))

end ShrincsGolfCandidate.V3.SignBgsTop
