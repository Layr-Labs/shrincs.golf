import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardChain
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardQuery

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaf (Cursor start_leaf finish_leaf tailFrame tailClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (childSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (leafHeader_prf leafHeader)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardChain (guardFrame workFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop (round prepare_stop)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (slot_frame no_stores widen_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private guardWalk from ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf
open private capPointer digitPointer leafBase from
  ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop
open private clobbers from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardQuery

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 6

structure Inputs (s : MachineState) (b : Bool) (o selected leaf digit : Nat)
    (out : Word) (seed : Node) : Prop where
  seedLo : s.getMem 0#64 = seed.1
  seedHi : s.getMem 8#64 = seed.2
  owner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o
  selectedOwner : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected
  leafPtr : s.getMem 0xfff1b8#64 = leafBase b
  leafByte : s.getByte (leafAddr (round b).val) = BitVec.ofNat 8 leaf
  capPtr : s.getMem 0xfff1c0#64 = capPointer b
  capByte : s.getByte (capPointer b) = BitVec.ofNat 8 (rowCap (round b).val (rowDepth (round b).val))
  digitPtr : s.getMem 0xfff188#64 = digitPointer b
  digitByte : s.getByte (digitPointer b) = BitVec.ofNat 8 digit
  digestMem : s.getMem 0xfff1e8#64 = digest
  save : s.getMem 0xfff1b0#64 = out

abbrev frame (i : Nat) (out : Word) (tracked : Prop) [Decidable tracked] : List (Nat × Nat) :=
  hashFrame ++ [(0xfff168, 0xfff170), (0xfff210, 0xfff258),
    ((nodeSlot i).toNat, (nodeSlot i).toNat + 24)] ++
    if tracked then [(out.toNat, out.toNat + 24)] else []

/-- A guarded leaf issues its seed request, runs the possibly split guard
chain, saves the selected prefix, and compresses the leaf with its child. -/
theorem run (s : MachineState) (b : Bool) (seed : Node) (o selected i leaf digit : Nat)
    (next p ta out : Word) (child : NodeC)
    (ho : o < 256) (hos : selected < 256) (hi : i < 2 ^ rowDepth (round b).val) (hl : leaf < 16)
    (hd : digit ≤ rowCap (round b).val (rowDepth (round b).val))
    (hout : SlotValid out) (houtLo : 0x2000 ≤ out.toNat) (houtHi : out.toNat + 24 ≤ 0x24b8)
    (h : Cursor s (round b) o i next p ta) (hin : Inputs s b o selected leaf digit out seed)
    (hx : if next = 0#64 then child = zeroNodeC else
      SlotValid p ∧ (p.toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ p.toNat) ∧ SlotAt s p child) :
    let r := round b
    let cap := rowCap r.val (rowDepth r.val)
    let stop := cap - if o = selected ∧ i = leaf then digit else 0
    SimRun signImage s (SignBgsLeaf.leaf seed ta r.val o i stop child) 1072
      (fun t yn c => Cursor t r o (i + 1) next (p + 24#64) ta ∧ SlotAt t (nodeSlot i) yn.1 ∧
        (o = selected ∧ i = leaf → SlotAt t out yn.2) ∧
        MemEqOutside (frame i out (o = selected ∧ i = leaf)) s t ∧
        c.cycles ≤ 520 + 173 * cap ∧ c.blocks = 2 + cap ∧ c.calls = 2 + cap) := by
  dsimp only
  let r := round b
  let cap := rowCap r.val (rowDepth r.val)
  let tracked := o = selected ∧ i = leaf
  let stop := cap - if tracked then digit else 0
  have hc : cap ≤ 12 := by cases b <;> decide
  have hstop : stop ≤ cap := Nat.sub_le ..
  have hi' : i < 16 := by
    change i < 2 ^ rowDepth r.val at hi
    have hh : 2 ^ rowDepth r.val ≤ 16 := by cases b <;> decide
    omega
  have hg : rowHasGuard r.val = true := by cases b <;> rfl
  obtain ⟨u, n, hsu, hn, hu⟩ := start_leaf s r o i next p ta child ho hi h hx
  have hp : u.pc = 0x2c9c#64 := by simpa only [hg, if_true] using hu.pc
  have hhead : u.getReg .x25 + 1#64 = w0PrfBgs r.val o i := by
    rw [hu.header, leafHeader_prf r.val o i r.isLt ho hi']
  have hquery := SignBgsRunGuardQuery.guard_query u seed ta r.val o i hp
    ((hu.regs .x20 (by decide)).trans h.answer) ((hu.regs .x24 (by decide)).trans h.digestReg)
    hhead ((hu.mem digest (by decide)).trans h.pos)
    ((hu.mem 0#64 (by decide)).trans hin.seedLo) ((hu.mem 8#64 (by decide)).trans hin.seedHi)
  have hfirst := (SimRun.steps_then hsu hquery).then_steps_var (M := 23)
      (Q := fun w a c => SignBgsRunGuardChain.Inputs w r o selected i leaf cap stop out ta a ∧
        w.getReg .x25 = leafHeader r.val o i ∧
        w.getReg .x26 = nodeSlot i + 16#64 ∧ SlotAt w childSlot child ∧
        (∀ g ∈ ([.x8, .x18, .x19, .x21, .x22, .x27] : List Reg), w.getReg g = s.getReg g) ∧
        MemEqOutside (SignBgsRunLeaf.prefixFrame ++ hashFrame) s w ∧
        c.blocks = 1 ∧ c.calls = 1 ∧ c.cycles ≤ 198) (by
    rintro v a c ⟨c', ⟨hpc, ha, hr, hm, rfl⟩, _, rfl⟩ _
    have hmem := hu.mem.append hm
    have hvr (g : Reg) (h₁ : g ∉ clobbers) (h₂ : g ∉ SignBgsRunLeafInput.inputClobbers) :=
      (hr g h₁).trans (hu.regs g h₂)
    have hbyte (a : Word)
        (hh : ∀ rg ∈ SignBgsRunLeaf.prefixFrame ++ hashFrame, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat) :=
      hmem.getByte (by decide) a hh
    have hLeaf (b : Bool) : leafBase b + 24#64 = leafAddr (round b).val := by cases b <;> rfl
    have hInputs : SignBgsRunGuardStop.Inputs v b o selected i leaf cap digit a := by
      refine ⟨hpc, (hr .x2 (by decide)).trans hu.stack, ?_, ?_, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hvr .x20 (by decide) (by decide)).trans h.answer
      · exact (hvr .x9 (by decide) (by decide)).trans h.radix
      · exact (hmem _ (by decide)).trans hin.capPtr
      · exact (hbyte _ (by cases b <;> decide)).trans hin.capByte
      · exact (hmem _ (by decide)).trans hin.owner
      · exact (hmem _ (by decide)).trans hin.selectedOwner
      · exact (hvr .x19 (by decide) (by decide)).trans h.leaf
      · exact (hmem _ (by decide)).trans hin.leafPtr
      · rw [hLeaf]
        exact (hbyte _ (by cases b <;> decide)).trans hin.leafByte
      · exact (hmem _ (by decide)).trans hin.digitPtr
      · exact (hbyte _ (by cases b <;> decide)).trans hin.digitByte
    obtain ⟨w, k, cyc, hw, hk, hcy, hwP⟩ :=
      prepare_stop v b o selected i leaf cap digit a ho hos hi' hl hd hc hInputs
    have hwMem := hmem.trans (no_stores hwP.mem _)
    have hwByte (q : Word) : w.getByte q = v.getByte q := by
      unfold MachineState.getByte
      rw [hwP.mem]
    have hwRegs (g : Reg) (h₁ : g ∉ SignBgsRunGuardStop.clobbers)
        (h₂ : g ∉ clobbers) (h₃ : g ∉ SignBgsRunLeafInput.inputClobbers) :=
      (hwP.regs g h₁).trans (hvr g h₂ h₃)
    have hwHeader : w.getReg .x25 = leafHeader r.val o i :=
      (hwP.regs .x25 (by decide)).trans ((hr .x25 (by decide)).trans hu.header)
    refine ⟨k, cyc, w, hk, hw, ⟨⟨hwP.pc, hwP.stack, hwP.answerPtr, ?_, ?_, hwP.digitReg, hwP.stopReg,
      hwP.capReg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hwHeader, ?_, ?_, ?_, hwMem,
      by simp [ExecCost.add], by simp [ExecCost.add], by simp [ExecCost.add]; omega⟩⟩
    · exact ⟨(hwP.mem _).trans ha.1, (hwP.mem _).trans ha.2.1, (hwP.mem _).trans ha.2.2.1,
        (hwP.mem _).trans ha.2.2.2⟩
    · exact (congrArg (· + 4#64) hwHeader).trans (SignBgsRunGuardArgs.header_guard _ _ _ r.isLt ho hi')
    · exact (hwMem _ (by decide)).trans h.pos
    · exact (hwMem _ (by decide)).trans hin.digestMem
    · exact (hwMem _ (by decide)).trans h.mask
    · exact (hwMem _ (by decide)).trans hin.owner
    · exact (hwMem _ (by decide)).trans hin.selectedOwner
    · exact (hwRegs .x19 (by decide) (by decide) (by decide)).trans h.leaf
    · exact (hwMem _ (by decide)).trans hin.leafPtr
    · exact (hwByte _).trans ((hbyte _ (by cases b <;> decide)).trans hin.leafByte)
    · exact (hwMem _ (by decide)).trans hin.save
    · exact (hwRegs .x26 (by decide) (by decide) (by decide)).trans h.slot
    · have hSlot := slot_frame (by unfold SlotValid; decide) hu.childSlot hm (by decide)
      exact ⟨(hwP.mem _).trans hSlot.1, (hwP.mem _).trans hSlot.2.1, (hwP.mem _).trans hSlot.2.2⟩
    · intro g hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hwRegs _ (by decide) (by decide) (by decide))
  let request := fun k g => reqBgsGuard r.val o i k ta g
  let nextIdeal (a : BitVec 256) : OracleComp HashSpec (NodeC × NodeC) := do
    let (mid, last) ← SignBgsSchedule.walk request (loNodeC a) cap stop
    let reply ← qQuery (reqBgsLeaf r.val o i ta last child)
    return (loNodeC reply, mid)
  let Post (t : MachineState) (yn : NodeC × NodeC) (c : ExecCost) : Prop :=
    Cursor t r o (i + 1) next (p + 24#64) ta ∧ SlotAt t (nodeSlot i) yn.1 ∧
      (tracked → SlotAt t out yn.2) ∧ MemEqOutside (frame i out tracked) s t ∧
      c.cycles ≤ 520 + 173 * cap ∧ c.blocks = 2 + cap ∧ c.calls = 2 + cap
  have hie : SignBgsLeaf.leaf seed ta r.val o i stop child =
      (qQuery (reqPrfBgs r.val o i ta seed) >>= nextIdeal) := by
    unfold SignBgsLeaf.leaf guardWalk
    simp only [hg, if_true, bind_assoc, nextIdeal, request, cap]
  change SimRun signImage s (SignBgsLeaf.leaf seed ta r.val o i stop child) 1072 Post
  rw [hie]
  have hfirst' := hfirst.conseq (show n + 18 + 23 ≤ 60 by omega) (fun _ _ _ hp _ => hp)
  refine SimRun.bind_accumulate (m₁ := 60) (m₂ := 1012) (ideal₂ := nextIdeal) (P := Post) hfirst' ?_
  rintro w a c₁ ⟨hw, hh, hslot, hchild, hregs, hm, hb₁, ha₁, hc₁⟩ _
  have hchain := SignBgsRunGuardChain.run w r o selected i leaf cap stop out ta a
    ho hos hi' hl hout houtLo houtHi hstop hc hw
  change SimRun signImage w (SignBgsSchedule.walk request (loNodeC a) cap stop >>= fun g =>
    qQuery (reqBgsLeaf r.val o i ta g.2 child) >>= pure ∘ fun a => (loNodeC a, g.1)) 1012 _
  refine SimRun.bind_accumulate (m₁ := 950) (m₂ := 62) (P := fun t x c => Post t x (c₁.add c)) hchain ?_
  rintro v ⟨mid, last⟩ c₂ ⟨hv, hb₂, ha₂, hc₂⟩ _
  have hMem (q : Word) (hq : q.toNat = 0xfff1d0 ∨ q.toNat = 0xfff1c8 ∨ q.toNat = 0xfff1d8 ∨ q.toNat = 0xfff650) :
      v.getMem q = s.getMem q := by
    have hq' : ∀ rg ∈ guardFrame out, q.toNat < rg.1 ∨ rg.2 ≤ q.toNat := by
      intro rg hrg
      simp only [guardFrame, workFrame, hashFrame, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
    exact (hv.mem q hq').trans (hm q (by
      rcases hq with hq | hq | hq | hq <;> simp [SignBgsRunLeaf.prefixFrame, hashFrame, hq]))
  have hstable (g : Reg) (hn : g ∉ SignBgsRunGuardChain.clobbers)
      (hg : g ∈ ([.x8, .x18, .x19, .x21, .x22, .x27] : List Reg)) :=
    (hv.regs g hn).trans (hregs g hg)
  have hrun := finish_leaf v r o i ta last child ho hi' hv.pc hv.sp hv.digestReg
    ((hMem _ (by decide)).trans h.pos) ((hv.regs .x25 (by decide)).trans hh) hv.answer hv.radix
    ((hMem _ (by decide)).trans h.mask) ((hv.regs .x26 (by decide)).trans hslot)
    hv.g0 hv.g1 hv.g2 (slot_frame (by unfold SlotValid; decide) hchild hv.mem (by
      intro rg hrg
      simp only [guardFrame, workFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [show childSlot.toNat = 0xfff240 by rfl, Prod.fst, Prod.snd] <;> omega))
  rw [← map_eq_bind_pure_comp]
  refine (hrun.map (fun a => (loNodeC a, mid))).conseq le_rfl ?_
  rintro t x c₃ ⟨a, ⟨ht, rfl⟩, rfl⟩ _
  have htail (q : Word) (hq : q.toNat = 0xfff1d0 ∨ q.toNat = 0xfff1c8 ∨ q.toNat = 0xfff1d8 ∨ q.toNat = 0xfff650) :
      t.getMem q = s.getMem q := (ht.mem q (by
    have hp : (nodeSlot i).toNat = 0xfff258 + 24 * i := by
      unfold nodeSlot
      exact bv_ofNat_toNat_of_lt (by omega)
    intro rg hrg
    simp only [tailFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | (rw [hp]; omega))).trans (hMem q hq)
  have hsaved (htr : tracked) : SlotAt t out mid := slot_frame hout (hv.saved htr) ht.mem (by
    have hp : (nodeSlot i).toNat = 0xfff258 + 24 * i := by
      unfold nodeSlot
      exact bv_ofNat_toNat_of_lt (by omega)
    intro rg hrg
    simp only [tailFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | (rw [hp]; omega))
  have hf : MemEqOutside (frame i out tracked) s t := by
    have hincl : ∀ rg ∈ SignBgsRunLeaf.prefixFrame ++ hashFrame ++ workFrame ++ tailFrame i,
        ∃ rr ∈ frame i out tracked, rr.1 ≤ rg.1 ∧ rg.2 ≤ rr.2 := by
      intro rg hrg
      simp only [SignBgsRunLeaf.prefixFrame, workFrame, tailFrame, hashFrame, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact ⟨(0x1000, 0x1040), by simp [frame, hashFrame], by decide, by decide⟩
        | exact ⟨(0x1180, 0x11a0), by simp [frame, hashFrame], by decide, by decide⟩
        | exact ⟨(0xfff168, 0xfff170), by simp [frame, hashFrame], by decide, by decide⟩
        | exact ⟨(0xfff210, 0xfff258), by simp [frame, hashFrame], by decide, by decide⟩
        | exact ⟨_, by simp [frame, hashFrame], le_rfl, le_rfl⟩
    by_cases htr : tracked
    · apply (widen_frame hm ?_).trans ((widen_frame hv.mem ?_).trans (widen_frame ht.mem ?_))
      · intro rg hr
        exact hincl rg (by simp only [List.mem_append] at hr ⊢; tauto)
      · intro rg hr
        simp only [guardFrame, List.mem_append, List.mem_singleton] at hr
        rcases hr with hh | rfl
        · exact hincl rg (by simp only [List.mem_append]; tauto)
        · exact ⟨_, by simp [frame, htr], le_rfl, le_rfl⟩
      · intro rg hr
        exact hincl rg (List.mem_append_right _ hr)
    · exact widen_frame ((hm.append (hv.untouched htr)).append ht.mem) hincl
  refine ⟨⟨ht.pc, ht.stack, (ht.regs .x8 (by decide)).trans ((hstable .x8 (by decide) (by simp)).trans h.depth),
    ht.radix, (ht.regs .x18 (by decide)).trans ((hstable .x18 (by decide) (by simp)).trans h.round),
    ?_, ht.answer, ?_, ?_, ht.digestReg, ht.slotPtr, ?_,
    (htail _ (by decide)).trans h.mask, (htail _ (by decide)).trans h.header,
    (htail _ (by decide)).trans h.nextMem, (htail _ (by decide)).trans h.pos⟩,
    ht.node, hsaved, hf, ?_, ?_, ?_⟩
  · rw [ht.leaf, hstable .x19 (by decide) (by simp), h.leaf, bv_ofNat_add]
  · rw [ht.leafOffset, hstable .x21 (by decide) (by simp), h.leafOffset, bv_ofNat_add]
    congr 1
  · rw [ht.child, hstable .x22 (by decide) (by simp), h.nextChild]
  · rw [ht.counter, hstable .x27 (by decide) (by simp), h.counter, bv_ofNat_add]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardLeaf
