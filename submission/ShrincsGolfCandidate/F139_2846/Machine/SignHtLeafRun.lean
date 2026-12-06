import ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafStep (At)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (NodeAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop (Layout)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun (frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (seedSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix (writesSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase (callClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal (leafBlocks leafCalls)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private abbrev beforeWriteClobbers := Reg.x1 :: callClobbers
abbrev clobbers := beforeWriteClobbers ++ SignHtLeafStep.writeClobbers

abbrev steps (l : Fin 4) :=
  26 + max (SignWotsLeaf.steps l) (SignWotsLeafFullRun.steps l)

abbrev cycles (l : Fin 4) :=
  26 + max (SignWotsLeaf.cycles l) (SignWotsLeafFullRun.cycles l)

structure Ready (s : MachineState) (p leafSp digits sig tree : Word) (seed : Node)
    (l : Fin 4) (selected i n : Nat) (auth₀ : NodeM) : Prop where
  state : At s p digits sig tree l selected i n auth₀
  one : s.getReg .x15 = 1#64
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

structure Post (s t : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (selected i n : Nat) (auth₀ : NodeM) (leaf : SignHtLeaves.Leaf l) (c : ExecCost) : Prop where
  pc : t.pc = (if n = 1 then 0x2420#64 else 0x23b8#64)
  next : Ready t p leafSp digits sig tree seed l selected (i + 1) (n - 1) auth₀
  node : NodeAt t i leaf.node
  slots : ∀ nodes, leaf.prefixes = some nodes → ∀ j : Fin (htL l), SlotAt t (writesSlot sig j.val) (nodes j)
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (frame leafSp sig l ++ SignHtLeafStep.slotRange i) s t
  quiet : i ≠ selected → MemEqOutside (SignWotsLeaf.frame leafSp ++ SignHtLeafStep.slotRange i) s t
  time : c.cycles ≤ cycles l
  blocks : c.blocks = (if i = selected ^^^ 1 then 0 else leafBlocks l)
  calls : c.calls = (if i = selected ^^^ 1 then 0 else leafCalls l)

private theorem eqMem_frame {s t : MachineState} {rs : List (Nat × Nat)} (h : t.mem = s.mem) :
    MemEqOutside rs s t := by
  intro a _
  simp only [MachineState.getMem, h]

private theorem at_of_frame {s t : MachineState} {p leafSp digits sig tree : Word} {l : Fin 4}
    {selected i n : Nat} {sibling : NodeM} (h : At s p digits sig tree l selected i n sibling)
    (hReg : RegsPreserved beforeWriteClobbers s t) (hMem : MemEqOutside (frame leafSp sig l) s t)
    (hSp : p = leafSp + 736#64) (hSpNat : p.toNat = leafSp.toNat + 736)
    (hP : p.toNat + 160 ≤ MEMORY_BYTES) (hLeaf : 0x1320 + 48 ≤ leafSp.toNat)
    (hSig : sig.toNat + 24 * htL l ≤ leafSp.toNat - 48) :
    At t p digits sig tree l selected i n sibling := by
  have keep (d : Nat) (hd : d ≤ 48) :
      t.getMem (p + BitVec.ofNat 64 d) = s.getMem (p + BitVec.ofNat 64 d) := by
    apply hMem
    rw [address_toNat p d (by omega)]
    intro r hr
    simp only [frame, SignWotsLeaf.frame, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
  exact ⟨(hReg .x2 (by decide)).trans h.stack, (hReg .x8 (by decide)).trans h.treeReg,
    (hReg .x9 (by decide)).trans h.layerReg, (hReg .x18 (by decide)).trans h.selectedDelta,
    (hReg .x19 (by decide)).trans h.siblingHigh, (hReg .x20 (by decide)).trans h.siblingLow,
    (hReg .x21 (by decide)).trans h.remaining, (hReg .x22 (by decide)).trans h.indexReg,
    (hReg .x23 (by decide)).trans h.addressReg, (hReg .x25 (by decide)).trans h.sigReg,
    (hReg .x27 (by decide)).trans h.lastReg,
    (keep 32 (by decide)).trans h.lenMem, (keep 40 (by decide)).trans h.digitsMem,
    (keep 48 (by decide)).trans h.selectedMem⟩

private theorem seed_kept {s t : MachineState} {leafSp sig : Word} {i : Nat} {l : Fin 4}
    (hMem : MemEqOutside (frame leafSp sig l ++ SignHtLeafStep.slotRange i) s t)
    (hLeaf : 0x1320 + 48 ≤ leafSp.toNat) (hSig : 0x1320 ≤ sig.toNat)
    (a : Word) (ha : a.toNat < 0x1000) :
    t.getMem a = s.getMem a := by
  apply hMem
  intro r hr
  simp only [frame, SignWotsLeaf.frame, SignHtLeafStep.slotRange, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> left <;> simp only [Prod.fst] <;> omega

private theorem publish (s v : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (selected i n : Nat) (auth₀ : NodeM) (leaf : SignHtLeaves.Leaf l)
    (h : Ready s p leafSp digits sig tree seed l selected i n auth₀)
    (hV : v.pc = 0x2404#64) (hv0 : v.getReg .x10 = (packNodeM leaf.node).1)
    (hv1 : v.getReg .x11 = (packNodeM leaf.node).2) (hvOne : v.getReg .x15 = 1#64)
    (hvSlots : ∀ nodes, leaf.prefixes = some nodes → ∀ j : Fin (htL l), SlotAt v (writesSlot sig j.val) (nodes j))
    (hvReg : RegsPreserved beforeWriteClobbers s v) (hvMem : MemEqOutside (frame leafSp sig l) s v)
    (hvQuiet : i ≠ selected → MemEqOutside (SignWotsLeaf.frame leafSp) s v)
    (layout : Layout leafSp digits sig l) (hSp : p = leafSp + 736#64)
    (hSpNat : p.toNat = leafSp.toNat + 736)
    (hPlo : 0x8000 ≤ p.toNat) (hPhi : p.toNat + 160 ≤ MEMORY_BYTES)
    (hi : i < 1024) (hn : 0 < n ∧ n ≤ 1024) (hSigTop : sig.toNat + 24 * htL l ≤ 0x4000) :
    ∃ t, Steps signImage v 7 7 t ∧
      t.pc = (if n = 1 then 0x2420#64 else 0x23b8#64) ∧
      Ready t p leafSp digits sig tree seed l selected (i + 1) (n - 1) auth₀ ∧ NodeAt t i leaf.node ∧
      (∀ nodes, leaf.prefixes = some nodes → ∀ j : Fin (htL l), SlotAt t (writesSlot sig j.val) (nodes j)) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (frame leafSp sig l ++ SignHtLeafStep.slotRange i) s t ∧
      (i ≠ selected → MemEqOutside (SignWotsLeaf.frame leafSp ++ SignHtLeafStep.slotRange i) s t) := by
  have hv := at_of_frame h.state hvReg hvMem hSp hSpNat hPhi layout.lower layout.sigHi
  obtain ⟨t, hvt, htPc, htAt, htNode, htReg, htMem⟩ :=
    SignHtLeafStep.write v p digits sig tree l selected i n auth₀ leaf.node hv hV hv0 hv1 hi hn hPlo hPhi
  have hm := hvMem.append htMem
  refine ⟨t, hvt, htPc, ⟨htAt, (htReg .x15 (by decide)).trans hvOne,
    (seed_kept hm layout.lower layout.sigLo _ (by decide)).trans h.seed0,
    (seed_kept hm layout.lower layout.sigLo _ (by decide)).trans h.seed1⟩, htNode, ?_,
    hvReg.trans htReg (fun _ x => List.mem_append_left _ x) (fun _ x => List.mem_append_right _ x), hm, fun hn => (hvQuiet hn).append htMem⟩
  intro nodes hNodes j
  apply slotAt_of_mem _ (hvSlots nodes hNodes j)
  intro k
  have hj := j.isLt
  have hk := k.isLt
  apply htMem
  rw [writesSlot, BitVec.add_assoc, bv_ofNat_add, address_toNat sig _ (by omega)]
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  left
  simp only [Prod.fst]
  omega

private structure CallPost (s t : MachineState) (leafSp sig : Word) (l : Fin 4) (selected i : Nat) (out : SignHtLeaves.Leaf l)
    (c : ExecCost) : Prop where
  pc : t.pc = 0x2400#64
  low : t.getReg .x10 = (packNodeM out.node).1
  high : t.getReg .x11 = (packNodeM out.node).2
  slots : ∀ nodes, out.prefixes = some nodes → ∀ i, SlotAt t (writesSlot sig i.val) (nodes i)
  regs : RegsPreserved callClobbers s t
  mem : MemEqOutside (frame leafSp sig l) s t
  quiet : i ≠ selected → MemEqOutside (SignWotsLeaf.frame leafSp) s t
  time : c.cycles ≤ max (SignWotsLeaf.cycles l) (SignWotsLeafFullRun.cycles l)
  blocks : c.blocks = leafBlocks l
  calls : c.calls = leafCalls l

private theorem complete (s u : MachineState) (p leafSp digits sig tree : Word) (seed : Node)
    (l : Fin 4) (selected i n : Nat) (auth₀ : NodeM)
    (h : Ready s p leafSp digits sig tree seed l selected i n auth₀)
    (hSetup : Steps signImage s 18 18 u) (hReg : RegsPreserved beforeWriteClobbers s u)
    (hMem : u.mem = s.mem) (layout : Layout leafSp digits sig l) (hSp : p = leafSp + 736#64)
    (hSpNat : p.toNat = leafSp.toNat + 736) (hPlo : 0x8000 ≤ p.toNat) (hPhi : p.toNat + 160 ≤ MEMORY_BYTES)
    (hi : i < 1024) (hn : 0 < n ∧ n ≤ 1024) (hSigTop : sig.toNat + 24 * htL l ≤ 0x4000)
    (hNot : i ≠ selected ^^^ 1) (ideal : OracleComp HashSpec (SignHtLeaves.Leaf l))
    (hRun : SimRun signImage u ideal (max (SignWotsLeaf.steps l) (SignWotsLeafFullRun.steps l))
      (fun t a c => CallPost u t leafSp sig l selected i a c)) :
    SimRun signImage s ideal (steps l)
      (fun t a c => Post s t p leafSp digits sig tree seed l selected i n auth₀ a c) := by
  have hTail := hRun.then_steps_var (M := 8)
    (Q := fun t a c => Post s t p leafSp digits sig tree seed l selected i n auth₀ a
      ((ExecCost.mk 18 18 0 0).add c)) (by
    intro v a c hv _
    obtain ⟨w, hvw, hwPc, hwOne, hwRegs, hwMem⟩ := SignHtLeafStep.renew v hv.pc
    have hsw : RegsPreserved beforeWriteClobbers s w :=
      (hReg.trans hv.regs (fun _ x => x) (fun _ x => List.mem_cons_of_mem _ x)).trans hwRegs
        (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hswMem : MemEqOutside (frame leafSp sig l) s w :=
      ((eqMem_frame hMem).trans hv.mem).trans (eqMem_frame hwMem)
    have hwSlots : ∀ nodes, a.prefixes = some nodes → ∀ j, SlotAt w (writesSlot sig j.val) (nodes j) := by
      intro nodes hNodes j
      simpa only [SlotAt, MachineState.getMem, hwMem] using hv.slots nodes hNodes j
    obtain ⟨t, hwt, htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet⟩ :=
      publish s w p leafSp digits sig tree seed l selected i n auth₀ a h hwPc
        ((hwRegs .x10 (by decide)).trans hv.low) ((hwRegs .x11 (by decide)).trans hv.high)
        hwOne hwSlots hsw hswMem (fun hn => ((eqMem_frame hMem).trans (hv.quiet hn)).trans (eqMem_frame hwMem)) layout hSp hSpNat hPlo hPhi hi hn hSigTop
    refine ⟨8, 8, t, le_rfl, hvw.trans hwt, htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet, ?_, ?_, ?_⟩
    · change 18 + (c.cycles + 8) ≤ cycles l
      unfold cycles
      have hh := hv.time
      omega
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero, if_neg hNot] using hv.blocks
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero, if_neg hNot] using hv.calls)
  refine (SimRun.steps_then hSetup hTail).conseq (m₂ := steps l) (by unfold steps; omega) ?_
  rintro t a c ⟨_, ht, _, rfl⟩ _
  exact ht

/-- Process one leaf in the lower-layer tree sweep, reusing the sibling and
    signing only the selected leaf. -/
theorem step (s : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (selected i n : Nat) (auth₀ : NodeM) (rank : Fin (layerCount l))
    (h : Ready s p leafSp digits sig tree seed l selected i n auth₀)
    (hpc : s.pc = 0x23b8#64) (hi : i < 1024) (hSel : selected < 1024) (hn : 0 < n ∧ n ≤ 1024)
    (layout : Layout leafSp digits sig l) (hSp : p = leafSp + 736#64)
    (hSpNat : p.toNat = leafSp.toNat + 736) (hPlo : 0x8000 ≤ p.toNat) (hPhi : p.toNat + 160 ≤ MEMORY_BYTES)
    (hPal : p.toNat % 8 = 0) (hSigTop : sig.toNat + 24 * htL l ≤ 0x4000) (hTree : tree.toNat < 2 ^ 40)
    (hDigits : ∀ j : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (unrankWots l rank j)) :
    SimRun signImage s (SignHtLeaves.leafAt seed l tree selected auth₀ rank i) (steps l)
      (fun t a c => Post s t p leafSp digits sig tree seed l selected i n auth₀ a c) := by
  have hValid (d : Nat) (hd : d ≤ 48) (ha : d % 8 = 0) : accessValid (p + BitVec.ofNat 64 d) 8 = true := by
    apply accessValid_of_nat <;> rw [address_toNat p d (by omega)] <;> omega
  obtain ⟨u, hsu, huPc, hu0, hu1, huReg, huMem⟩ :=
    SignHtLeafStep.reuse s p digits sig tree l selected i n auth₀ h.state hpc
      (hValid 48 (by decide) (by decide)) h.one hi hSel
  have huRegs : RegsPreserved beforeWriteClobbers s u := huReg.mono (fun _ r => reg_mem_of_subset (by decide) r)
  by_cases hSibling : i = selected ^^^ 1
  · rw [if_pos hSibling] at huPc
    rw [SignHtLeaves.leafAt, if_pos hSibling]
    let a : SignHtLeaves.Leaf l := ⟨auth₀, none⟩
    obtain ⟨t, hut, htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet⟩ := publish s u p leafSp digits sig tree seed l
      selected i n auth₀ a h huPc hu0 hu1 ((huReg .x15 (by decide)).trans h.one) (by intro _ hh; cases hh)
      huRegs (eqMem_frame huMem) (fun _ => eqMem_frame huMem) layout hSp hSpNat hPlo hPhi hi hn hSigTop
    refine (SimRun.of_steps_val a (hsu.trans hut)).conseq (by unfold steps; omega) ?_
    rintro t' a' c ⟨rfl, rfl, rfl⟩ _
    exact ⟨htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet, by change 5 + 7 ≤ cycles l; unfold cycles; omega,
      by simp [hSibling], by simp [hSibling]⟩
  · rw [if_neg hSibling] at huPc
    have huAt := at_of_frame h.state huRegs (eqMem_frame huMem) hSp hSpNat hPhi layout.lower layout.sigHi
    obtain ⟨v, huv, hvPc, hvRa, hvSp, hvL, hvI, hvTree, hvLen, hvLast, hvD, hvSig, hvMode, hvReg, hvMem⟩ :=
      SignHtLeafStep.call u p digits sig tree leafSp l selected i n auth₀ huAt huPc
        (hValid 32 (by decide) (by decide)) (hValid 40 (by decide) (by decide)) hSp hi hSel
    have hsv := huRegs.trans hvReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hMem := hvMem.trans huMem
    have hvSeed0 : v.getMem 0#64 = seed.1 := by simpa only [MachineState.getMem, hMem] using h.seed0
    have hvSeed1 : v.getMem 8#64 = seed.2 := by simpa only [MachineState.getMem, hMem] using h.seed1
    have hvDigits (j : Fin (htL l)) : v.getByte (digits + BitVec.ofNat 64 j.val) =
        BitVec.ofNat 8 (unrankWots l rank j) :=
      by simpa only [MachineState.getByte, MachineState.getMem, hMem] using hDigits j
    apply complete s v p leafSp digits sig tree seed l selected i n auth₀ h
      (hsu.trans huv) hsv hMem layout hSp hSpNat hPlo hPhi hi hn hSigTop hSibling
    rw [SignHtLeaves.leafAt, if_neg hSibling]
    by_cases hSelected : i = selected
    · rw [if_pos hSelected] at hvD ⊢
      subst i
      have hFull : SignWotsLeafFullRun.Args v leafSp digits sig seed l selected tree :=
        ⟨hvPc, hvSp, hvL, hvI, hvTree, hvLen, hvLast, hvD, hvSig, hvMode, hvSeed0, hvSeed1⟩
      refine (SignWotsLeafFullRun.run v leafSp digits sig seed l selected tree hTree rank layout (by omega)
        hFull hvDigits).conseq (Nat.le_max_right ..) ?_
      intro t a c ht _
      exact ⟨(by rw [ht.pc, hvRa] <;> decide), ht.low, ht.high, (by
        intro nodes hn' j
        obtain ⟨xs, he, hj⟩ := ht.slots
        exact (Option.some.inj (hn'.symm.trans he)) ▸ hj j),
        ht.regs, ht.mem, (fun hn => (hn rfl).elim), ht.time.trans (Nat.le_max_right ..),
        by simpa only [leafBlocks, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.blocks,
        by simpa only [leafCalls, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.calls⟩
    · rw [if_neg hSelected] at hvD ⊢
      have hUnsigned : SignWotsLeaf.Args v leafSp seed l i tree :=
        ⟨hvPc, hvSp, hvL, hvI, hvTree, hvLen, hvLast, hvD, hvMode, hvSeed0, hvSeed1⟩
      have hLeaf := SignWotsLeaf.unsigned_run v leafSp seed l i tree layout.stack layout.lower (by omega) hTree hUnsigned
      have hMap := hLeaf.map (fun node : NodeM => (⟨node, none⟩ : SignHtLeaves.Leaf l))
      rw [show (do let node ← WotsSignIdeal.leaf seed l i tree; pure (⟨node, none⟩ : SignHtLeaves.Leaf l)) =
        (fun node : NodeM => (⟨node, none⟩ : SignHtLeaves.Leaf l)) <$> WotsSignIdeal.leaf seed l i tree from
          by simp only [map_eq_bind_pure_comp, Function.comp_def]]
      refine hMap.conseq (Nat.le_max_left ..) ?_
      rintro t _ c ⟨node, ht, rfl⟩ _
      exact ⟨(by rw [ht.pc, hvRa] <;> decide), ht.low, ht.high, (by intro _ hh; cases hh), ht.regs,
        ht.mem.mono (fun a ha r hr => ha r (List.mem_append_left _ hr)), (fun _ => ht.mem),
        ht.time.trans (Nat.le_max_left ..), by simpa only [leafBlocks, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.blocks,
        by simpa only [leafCalls, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.calls⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafRun
