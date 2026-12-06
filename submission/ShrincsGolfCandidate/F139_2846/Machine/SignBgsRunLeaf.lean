import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafInput

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafInput
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (childSlot hash_leaf)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot store_leaf)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private callClobbers from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall
open private guardWalk from ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure Cursor (s : MachineState) (r : Fin 12) (o i : Nat) (next p ta : Word) : Prop where
  pc : s.pc = 0x2c50#64
  stack : s.getReg .x2 = treeStack
  depth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val)
  radix : s.getReg .x9 = 139#64
  round : s.getReg .x18 = BitVec.ofNat 64 r.val
  leaf : s.getReg .x19 = BitVec.ofNat 64 i
  answer : s.getReg .x20 = 0x1180#64
  leafOffset : s.getReg .x21 = BitVec.ofNat 64 (1048576 * i)
  nextChild : s.getReg .x22 = p
  digestReg : s.getReg .x24 = digest
  slot : s.getReg .x26 = nodeSlot i + 16#64
  counter : s.getReg .x27 = BitVec.ofNat 64 i
  mask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64
  header : s.getMem 0xfff1c8#64 = leafHeader r.val o 0
  nextMem : s.getMem 0xfff1d8#64 = next
  pos : s.getMem digest = ta

abbrev tailFrame (i : Nat) : List (Nat × Nat) :=
  [(0xfff228, 0xfff240)] ++ hashFrame ++ [((nodeSlot i).toNat, (nodeSlot i).toNat + 24)]

abbrev tailClobbers : List Reg :=
  (callClobbers ++ VerifyMergeChain.clobbers) ++ SignBgsRunLeafStore.storeClobbers

structure TailPost (s t : MachineState) (i : Nat) (x : NodeC) : Prop where
  pc : t.pc = 0x2c50#64
  stack : t.getReg .x2 = treeStack
  answer : t.getReg .x20 = 0x1180#64
  radix : t.getReg .x9 = 139#64
  digestReg : t.getReg .x24 = digest
  leaf : t.getReg .x19 = s.getReg .x19 + 1#64
  child : t.getReg .x22 = s.getReg .x22 + 24#64
  leafOffset : t.getReg .x21 = s.getReg .x21 + 0x100000#64
  slotPtr : t.getReg .x26 = nodeSlot (i + 1) + 16#64
  counter : t.getReg .x27 = s.getReg .x27 + 1#64
  node : SlotAt t (nodeSlot i) x
  regs : RegsPreserved tailClobbers s t
  mem : MemEqOutside (tailFrame i) s t

/-- Compress the guard endpoint and the child, then store the folded leaf. -/
theorem finish_leaf (s : MachineState) (r : Fin 12) (o i : Nat) (ta : Word)
    (g x : NodeC) (ho : o < 256) (hi : i < 16)
    (hpc : s.pc = 0x2e24#64) (hsp : s.getReg .x2 = treeStack)
    (hd : s.getReg .x24 = digest) (hta : s.getMem digest = ta)
    (hh : s.getReg .x25 = leafHeader r.val o i)
    (hans : s.getReg .x20 = 0x1180#64) (hr : s.getReg .x9 = 139#64)
    (hm : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64)
    (hslot : s.getReg .x26 = nodeSlot i + 16#64)
    (hg0 : s.getReg .x14 = (chainSlot g).1) (hg1 : s.getReg .x13 = (chainSlot g).2.1)
    (hg2 : s.getReg .x12 = (chainSlot g).2.2) (hc : SlotAt s childSlot x) :
    SimRun signImage s (qQuery (reqBgsLeaf r.val o i ta g x)) 62
      (fun t ans c => TailPost s t i (loNodeC ans) ∧ c = ⟨62, 200, 1, 1⟩) := by
  have hh' : s.getReg .x25 + 8#64 = w0BgsLeaf r.val o i := by
    rw [hh, leafHeader_leaf r.val o i r.isLt ho hi]
  refine (hash_leaf s ta r.val o i g x hpc hsp hd hta hh' hg0 hg1 hg2 hc).then_steps_var
    (M := 28) ?_
  rintro t ans c ⟨htPc, htAns, htSp, htDigest, hreg, hmem, rfl⟩ _
  have htAnsReg := (hreg .x20 (by decide)).trans hans
  have htRadix := (hreg .x9 (by decide)).trans hr
  have htMask := (hmem 0xfff1d0#64 (by decide)).trans hm
  have htSlot := (hreg .x26 (by decide)).trans hslot
  let u := SignBgsRunLeafStore.store.res.toState t
  obtain ⟨hs, hp, hNode, hLeaf, hChild, hNext, hCount, hOff, hRegs, hFrame⟩ :=
    store_leaf t i ans hi htPc htSp htAnsReg htRadix htMask htSlot htAns
  refine ⟨28, 37, u, le_rfl, hs, ⟨hp, rfl, rfl, rfl, htDigest, ?_, ?_, ?_,
    hNext, ?_, hNode, ?_, hmem.append hFrame⟩, rfl⟩
  · rw [hLeaf, hreg .x19 (by decide)]
  · rw [hChild, hreg .x22 (by decide)]
  · rw [hOff, hreg .x21 (by decide)]
  · rw [hCount, hreg .x27 (by decide)]
  · exact hreg.trans hRegs (fun _ h => List.mem_append.mpr (.inl h))
      (fun _ h => List.mem_append.mpr (.inr h))

abbrev prefixFrame : List (Nat × Nat) := [(0xfff240, 0xfff258)]

structure Started (s t : MachineState) (r : Fin 12) (o i : Nat) (x : NodeC) : Prop where
  pc : t.pc = (if rowHasGuard r.val then 0x2c9c#64 else 0x2e18#64)
  stack : t.getReg .x2 = treeStack
  header : t.getReg .x25 = leafHeader r.val o i
  childSlot : SlotAt t SignBgsRunLeafCall.childSlot x
  regs : RegsPreserved inputClobbers s t
  mem : MemEqOutside prefixFrame s t

theorem start_leaf (s : MachineState) (r : Fin 12) (o i : Nat) (next p ta : Word) (x : NodeC)
    (ho : o < 256) (hi : i < 2 ^ rowDepth r.val) (h : Cursor s r o i next p ta)
    (hx : if next = 0#64 then x = zeroNodeC else
      SlotValid p ∧ (p.toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ p.toNat) ∧ SlotAt s p x) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 19 ∧ Started s t r o i x := by
  have hi' : i < 16 := by
    have hh : 2 ^ rowDepth r.val ≤ 16 := by fin_cases r <;> decide
    omega
  let u := leafBranch.res.toState s
  obtain ⟨hs₁, huPc, huReg, huMem⟩ := leaf_branch s r.val i (by omega) h.pc h.counter h.depth
  rw [if_pos hi] at huPc
  have hx' : if next = 0#64 then x = zeroNodeC else
      SlotValid p ∧ (p.toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ p.toNat) ∧ SlotAt u p x := by
    by_cases he : next = 0#64
    · simpa only [he, if_true] using hx
    · simp only [he, if_false] at hx ⊢
      refine ⟨hx.1, hx.2.1, ?_⟩
      change u.getMem p = _ ∧ u.getMem (p + 8#64) = _ ∧ u.getMem (p + 16#64) = _
      rw [huMem p, huMem (p + 8#64), huMem (p + 16#64)]
      exact hx.2.2
  obtain ⟨v, n, hs₂, h₂, hvPc, hvSp, hvChild, hvReg, hvMem⟩ :=
    child u next p x huPc ((huReg .x2 (by decide)).trans h.stack)
      ((huMem _).trans h.nextMem) ((huReg .x22 (by decide)).trans h.nextChild) hx'
  have hvR (reg : Reg) (hr : reg ∉ inputClobbers) : v.getReg reg = s.getReg reg :=
    (hvReg reg hr).trans (huReg reg (by intro hreg; simp at hreg; subst reg; exact hr (by decide)))
  have hvF : MemEqOutside prefixFrame s v := (fun a ha => (hvMem a ha).trans (huMem a))
  obtain ⟨t, k, hs₃, hk, hp, hhdr, htSp, htReg, htMem⟩ :=
    select_guard v r o i ho hi' hvPc hvSp ((hvR .x18 (by decide)).trans h.round)
      ((hvF _ (by decide)).trans h.header) ((hvR .x21 (by decide)).trans h.leafOffset)
  exact ⟨t, _, (hs₁.trans hs₂).trans hs₃, by omega, ⟨hp, htSp, hhdr, by
    simpa only [SlotAt, htMem] using hvChild, fun reg hr => (htReg reg hr).trans (hvR reg hr),
    fun a ha => (htMem a).trans (hvF a ha)⟩⟩

abbrev guardlessFrame (i : Nat) : List (Nat × Nat) := prefixFrame ++ tailFrame i

private theorem nextWord (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := bv_ofNat_add a b

/-- Execute one guardless leaf iteration in the compiled tree loop. -/
theorem guardless_leaf (s : MachineState) (seed : Node) (r : Fin 12) (o i stop : Nat)
    (next p ta : Word) (x : NodeC) (ho : o < 256) (hi : i < 2 ^ rowDepth r.val)
    (hguard : rowHasGuard r.val = false) (h : Cursor s r o i next p ta)
    (hx : if next = 0#64 then x = zeroNodeC else
      SlotValid p ∧ (p.toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ p.toNat) ∧ SlotAt s p x) :
    SimRun signImage s (SignBgsLeaf.leaf seed ta r.val o i stop x) 84 (fun t yn c =>
      Cursor t r o (i + 1) next (p + 24#64) ta ∧ SlotAt t (nodeSlot i) yn.1 ∧
        yn.2 = zeroNodeC ∧ MemEqOutside (guardlessFrame i) s t ∧
        c.cycles ≤ 222 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hi' : i < 16 := by
    have hh : 2 ^ rowDepth r.val ≤ 16 := by fin_cases r <;> decide
    omega
  obtain ⟨u, n, hs, hn, hu⟩ := start_leaf s r o i next p ta x ho hi h hx
  have hpc : u.pc = 0x2e18#64 := by simpa only [hguard, Bool.false_eq_true, if_false] using hu.pc
  let v := noGuard.res.toState u
  obtain ⟨hv, hvPc, h0, h1, h2, hvReg, hvMem⟩ := zero_guard u hpc
  have hReg (reg : Reg) (hj : reg ∉ [.x12, .x13, .x14]) (hk : reg ∉ inputClobbers) :
      v.getReg reg = s.getReg reg := (hvReg reg hj).trans (hu.regs reg hk)
  have hFrame : MemEqOutside prefixFrame s v := fun a ha => (hvMem a).trans (hu.mem a ha)
  have hFinish := finish_leaf v r o i ta zeroNodeC x ho hi' hvPc
    ((hvReg .x2 (by decide)).trans hu.stack) ((hReg .x24 (by decide) (by decide)).trans h.digestReg)
    ((hFrame digest (by decide)).trans h.pos) ((hvReg .x25 (by decide)).trans hu.header)
    ((hReg .x20 (by decide) (by decide)).trans h.answer) ((hReg .x9 (by decide) (by decide)).trans h.radix)
    ((hFrame 0xfff1d0#64 (by decide)).trans h.mask)
    ((hReg .x26 (by decide) (by decide)).trans h.slot) h0 h1 h2
    (by
      change v.getMem childSlot = _ ∧ v.getMem (childSlot + 8#64) = _ ∧
        v.getMem (childSlot + 16#64) = _
      rw [hvMem childSlot, hvMem (childSlot + 8#64), hvMem (childSlot + 16#64)]
      exact hu.childSlot)
  have hrun := SimRun.steps_then (hs.trans hv) hFinish
  unfold SignBgsLeaf.leaf guardWalk
  simp only [hguard, Bool.false_eq_true, if_false, pure_bind]
  change SimRun signImage s
    (qQuery (reqBgsLeaf r.val o i ta zeroNodeC x) >>= pure ∘ fun a => (loNodeC a, zeroNodeC)) 84 _
  rw [← map_eq_bind_pure_comp]
  refine (hrun.map (fun ans => (loNodeC ans, zeroNodeC))).conseq (by omega) ?_
  rintro t y c ⟨a, ⟨c', ⟨ht, rfl⟩, _, rfl⟩, rfl⟩ _
  have hm := hFrame.append ht.mem
  have hkeep (a : Word) (ha : a.toNat ≥ 0xfff258 + 384 ∨ a.toNat < 0xfff210)
      (hs : a.toNat ≥ 0x11a0) : t.getMem a = s.getMem a := hm a (by
    intro rg hrg
    have hnat : (nodeSlot i).toNat = 0xfff258 + 24 * i := by
      unfold nodeSlot
      exact bv_ofNat_toNat_of_lt (by omega)
    simp only [prefixFrame, tailFrame, hashFrame, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | (rw [hnat]; omega))
  have hk (reg : Reg) (hc : reg ∉ tailClobbers) (hj : reg ∉ [.x12, .x13, .x14])
      (hu' : reg ∉ inputClobbers) : t.getReg reg = s.getReg reg :=
    (ht.regs reg hc).trans (hReg reg hj hu')
  refine ⟨⟨ht.pc, ht.stack, (hk .x8 (by decide) (by decide) (by decide)).trans h.depth,
    ht.radix, (hk .x18 (by decide) (by decide) (by decide)).trans h.round, ?_, ht.answer, ?_,
    ?_, ht.digestReg, ht.slotPtr, ?_, ?_, ?_, ?_, ?_⟩, ht.node, rfl, hm, ?_, by simp [ExecCost.add],
    by simp [ExecCost.add]⟩
  · rw [ht.leaf, hReg .x19 (by decide) (by decide), h.leaf]
    exact nextWord i 1
  · rw [ht.leafOffset, hReg .x21 (by decide) (by decide), h.leafOffset]
    exact (nextWord (1048576 * i) 1048576).trans (congrArg (BitVec.ofNat 64) (by omega))
  · rw [ht.child, hReg .x22 (by decide) (by decide), h.nextChild]
  · rw [ht.counter, hReg .x27 (by decide) (by decide), h.counter]
    exact nextWord i 1
  · exact (hkeep _ (by decide) (by decide)).trans h.mask
  · exact (hkeep _ (by decide) (by decide)).trans h.header
  · exact (hkeep _ (by decide) (by decide)).trans h.nextMem
  · exact (hkeep _ (by decide) (by decide)).trans h.pos
  · simp [ExecCost.add]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaf
