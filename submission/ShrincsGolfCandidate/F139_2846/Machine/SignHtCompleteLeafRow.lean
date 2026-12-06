import ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteLeafRow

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

open SignHtLeafRun (Ready)
open private beforeWriteClobbers eqMem_frame at_of_frame publish from
  ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafRun
open private xor_one_ne from ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves
open SignBgsSchedule (row)
open SignHtRowStep (treeAddress)

private theorem skip_cost_step (skip cost n i : Nat) :
    (if i = skip then 0 else cost) +
      (n - if i + 1 ≤ skip ∧ skip < i + 1 + n then 1 else 0) * cost =
      (n + 1 - if i ≤ skip ∧ skip < i + (n + 1) then 1 else 0) * cost := by
  by_cases he : i = skip
  · subst skip
    simp [show ¬i + 1 ≤ i by omega]
  · by_cases hin : i + 1 ≤ skip ∧ skip < i + 1 + n
    · have ht : i ≤ skip ∧ skip < i + (n + 1) := by omega
      have hn : 1 ≤ n := by omega
      simp only [if_neg he, if_pos hin, if_pos ht, Nat.add_sub_cancel]
      calc
        cost + (n - 1) * cost = (1 + (n - 1)) * cost := by rw [Nat.add_mul, Nat.one_mul]
        _ = n * cost := by rw [show 1 + (n - 1) = n by omega]
    · have ht : ¬(i ≤ skip ∧ skip < i + (n + 1)) := by omega
      simp only [if_neg he, if_neg hin, if_neg ht, Nat.sub_zero, Nat.succ_mul, Nat.add_comm cost]

abbrev treeRange (i n : Nat) : List (Nat × Nat) := [(0x4000 + 16 * i, 0x4000 + 16 * (i + n))]
abbrev frame (leafSp sig : Word) (l : Fin 4) (selected i n : Nat) :=
  (if i ≤ selected ∧ selected < i + n then SignWotsLeafPrefixRun.frame leafSp sig l
    else SignWotsLeaf.frame leafSp) ++ treeRange i n

structure Bounds (p leafSp digits sig tree : Word) (l : Fin 4) (selected : Nat) : Prop where
  wots : Layout leafSp digits sig l
  stack : p = leafSp + 736#64
  stackNat : p.toNat = leafSp.toNat + 736
  stackLo : 0x8000 ≤ p.toNat
  stackHi : p.toNat + 160 ≤ MEMORY_BYTES
  stackAlign : p.toNat % 8 = 0
  sigTop : sig.toNat + 24 * htL l ≤ 0x4000
  treeBits : tree.toNat < 2 ^ 40
  selectedLt : selected < 1024

private theorem mem_of_bounds {s t : MachineState} {leafSp sig : Word} {l : Fin 4}
    {sel i n : Nat} (h : MemEqOutside (frame leafSp sig l sel i n) s t)
    (a : Word) (hWork : a.toNat < 0x1000 ∨ 0x1320 ≤ a.toNat)
    (hStack : a.toNat < leafSp.toNat - 48 ∨ leafSp.toNat + 736 ≤ a.toNat)
    (hTree : a.toNat < 0x4000 + 16 * i ∨ 0x4000 + 16 * (i + n) ≤ a.toNat)
    (hSig : i ≤ sel ∧ sel < i + n → a.toNat < sig.toNat ∨ sig.toNat + 24 * htL l ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply h
  intro r hr
  by_cases hs : i ≤ sel ∧ sel < i + n
  · simp only [frame, if_pos hs, SignWotsLeafPrefixRun.frame, SignWotsLeaf.frame, treeRange,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hWork
    · exact hStack
    · exact hSig hs
    · exact hTree
  · simp only [frame, if_neg hs, SignWotsLeaf.frame, treeRange, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hWork
    · exact hStack
    · exact hTree

private theorem extend {s t : MachineState} {leafSp sig : Word} {l : Fin 4} {sel i n j m : Nat}
    (h : MemEqOutside (frame leafSp sig l sel i n) s t) (hlo : j ≤ i) (hhi : i + n ≤ j + m) :
    MemEqOutside (frame leafSp sig l sel j m) s t := by
  intro a ha
  have work := ha (0x1000, 0x1320) (by unfold frame; split <;> simp [SignWotsLeafPrefixRun.frame, SignWotsLeaf.frame])
  have stack := ha (leafSp.toNat - 48, leafSp.toNat + 736) (by unfold frame; split <;> simp [SignWotsLeafPrefixRun.frame, SignWotsLeaf.frame])
  have tree := ha (0x4000 + 16 * j, 0x4000 + 16 * (j + m)) (by simp [frame, treeRange])
  apply mem_of_bounds h a work stack (by simp only [Prod.fst, Prod.snd] at tree; omega) ?_
  intro hs
  have hs' : j ≤ sel ∧ sel < j + m := by omega
  exact ha (sig.toNat, sig.toNat + 24 * htL l) (by simp [frame, hs', SignWotsLeafPrefixRun.frame])

private theorem step_frame {s t : MachineState} {p leafSp digits sig tree : Word} {seed : Node}
    {l : Fin 4} {sel i n : Nat} {sibling : NodeM} {leaf : SignHtLeaves.Leaf l} {c : ExecCost}
    (h : SignHtLeafRun.Post s t p leafSp digits sig tree seed l sel i n sibling leaf c) :
    MemEqOutside (frame leafSp sig l sel i 1) s t := by
  by_cases he : i = sel
  · have hs : i ≤ sel ∧ sel < i + 1 := by omega
    simpa only [frame, if_pos hs, treeRange, SignHtLeafStep.slotRange] using h.mem
  · have hs : ¬(i ≤ sel ∧ sel < i + 1) := by omega
    simpa only [frame, if_neg hs, treeRange, SignHtLeafStep.slotRange] using h.quiet he

private theorem keep_digits {s t : MachineState} {p leafSp digits sig tree : Word} {l : Fin 4}
    {sel i n : Nat} (b : Bounds p leafSp digits sig tree l sel) (hi : i + n ≤ 1024)
    (h : MemEqOutside (frame leafSp sig l sel i n) s t) (j : Fin (htL l)) :
    t.getByte (digits + BitVec.ofNat 64 j.val) = s.getByte (digits + BitVec.ofNat 64 j.val) := by
  unfold MachineState.getByte
  have hj := j.isLt
  have hlo := b.wots.digitsLo
  have hhi := b.wots.digitsHi
  have ha : (alignToDword (digits + BitVec.ofNat 64 j.val)).toNat =
      (digits.toNat + j.val) / 8 * 8 := by
    rw [alignToDword_toNat, address_toNat digits _ (by omega)]
    omega
  have hal := b.stackAlign
  have hp := b.stackNat
  have hP := b.stackLo
  have hs := b.sigTop
  rw [mem_of_bounds h _ (by rw [ha]; omega) (by rw [ha]; omega)
    (by rw [ha]; omega) (fun _ => by rw [ha]; omega)]

private theorem keep_node {s t : MachineState} {p leafSp digits sig tree : Word} {l : Fin 4}
    {sel i n j : Nat} {node : NodeM} (b : Bounds p leafSp digits sig tree l sel)
    (h : MemEqOutside (frame leafSp sig l sel i n) s t) (hj : j < i ∧ i + n ≤ 1024)
    (hTable : 0x8000 ≤ leafSp.toNat - 48)
    (hn : NodeAt s j node) : NodeAt t j node := by
  have keep (d : Nat) (hd : d ≤ 8) :
      t.getMem (treeAddress j + BitVec.ofNat 64 d) = s.getMem (treeAddress j + BitVec.ofNat 64 d) := by
    have ha : (treeAddress j + BitVec.ofNat 64 d).toNat = 0x4000 + 16 * j + d := by
      rw [treeAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have hs := b.wots.sigHi
    have ht := b.sigTop
    have hlo := b.stackLo
    have hp := b.stackNat
    apply mem_of_bounds h _ (by rw [ha]; omega) ?_ (by rw [ha]; omega) (fun _ => by rw [ha]; omega)
    · rw [ha]
      omega
  have h0 := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans hn.1, (keep 8 (by decide)).trans hn.2⟩

private theorem keep_slots {s t : MachineState} {p leafSp digits sig tree : Word} {l : Fin 4}
    {sel i n : Nat} {nodes : Fin (htL l) → NodeC} (b : Bounds p leafSp digits sig tree l sel)
    (h : MemEqOutside (frame leafSp sig l sel i n) s t) (hSel : sel < i)
    (hs : ∀ j : Fin (htL l), SlotAt s (writesSlot sig j.val) (nodes j)) :
    ∀ j : Fin (htL l), SlotAt t (writesSlot sig j.val) (nodes j) := by
  intro j
  apply slotAt_of_mem _ (hs j)
  intro k
  have hj := j.isLt
  have hk := k.isLt
  have hTop := b.sigTop
  have hLo := b.wots.sigLo
  have hHi := b.wots.sigHi
  have hm : 0x4000 ≤ MEMORY_BYTES := by decide
  apply mem_of_bounds h _ ?_ ?_ ?_ (fun he => (by omega : False).elim) <;>
    rw [writesSlot, BitVec.add_assoc, bv_ofNat_add, address_toNat sig _ (by omega)] <;> omega

abbrev queried (skip i n : Nat) := n - if i ≤ skip ∧ skip < i + n then 1 else 0

structure Post (s t : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (sel i n : Nat) (sibling : NodeM) (leaves : Fin n → SignHtLeaves.Leaf l) (c : ExecCost) : Prop where
  pc : t.pc = 0x2420#64
  ready : Ready t p leafSp digits sig tree seed l sel (i + n) 0 sibling
  nodes : ∀ j : Fin n, NodeAt t (i + j.val) (leaves j).node
  slots : ∀ j : Fin n, i + j.val = sel → ∀ ns, (leaves j).prefixes = some ns →
    ∀ k : Fin (htL l), SlotAt t (writesSlot sig k.val) (ns k)
  regs : RegsPreserved SignHtLeafRun.clobbers s t
  mem : MemEqOutside (frame leafSp sig l sel i n) s t
  time : c.cycles ≤ SignHtLeafRun.cycles l * n
  blocks : c.blocks = queried (sel ^^^ 1) i n * leafBlocks l
  calls : c.calls = queried (sel ^^^ 1) i n * leafCalls l

private abbrev HasPrefixes {l : Fin 4} (leaf : SignHtLeaves.Leaf l) :=
  ∃ ns, leaf.prefixes = some ns

private structure CallPost (s t : MachineState) (leafSp sig : Word) (l : Fin 4) (selected i : Nat) (out : SignHtLeaves.Leaf l)
    (c : ExecCost) : Prop where
  pc : t.pc = 0x2400#64
  low : t.getReg .x10 = (packNodeM out.node).1
  high : t.getReg .x11 = (packNodeM out.node).2
  slots : ∀ nodes, out.prefixes = some nodes → ∀ i, SlotAt t (writesSlot sig i.val) (nodes i)
  regs : RegsPreserved callClobbers s t
  mem : MemEqOutside (SignWotsLeafPrefixRun.frame leafSp sig l) s t
  quiet : i ≠ selected → MemEqOutside (SignWotsLeaf.frame leafSp) s t
  time : c.cycles ≤ max (SignWotsLeaf.cycles l) (SignWotsLeafFullRun.cycles l)
  blocks : c.blocks = leafBlocks l
  calls : c.calls = leafCalls l

private theorem complete_selected (s u : MachineState) (p leafSp digits sig tree : Word) (seed : Node)
    (l : Fin 4) (selected i n : Nat) (auth₀ : NodeM)
    (h : Ready s p leafSp digits sig tree seed l selected i n auth₀)
    (hSetup : Steps signImage s 18 18 u) (hReg : RegsPreserved beforeWriteClobbers s u)
    (hMem : u.mem = s.mem) (layout : Layout leafSp digits sig l) (hSp : p = leafSp + 736#64)
    (hSpNat : p.toNat = leafSp.toNat + 736) (hPlo : 0x8000 ≤ p.toNat) (hPhi : p.toNat + 160 ≤ MEMORY_BYTES)
    (hi : i < 1024) (hn : 0 < n ∧ n ≤ 1024) (hSigTop : sig.toNat + 24 * htL l ≤ 0x4000)
    (hNot : i ≠ selected ^^^ 1) (ideal : OracleComp HashSpec (SignHtLeaves.Leaf l))
    (hRun : SimRun signImage u ideal (max (SignWotsLeaf.steps l) (SignWotsLeafFullRun.steps l))
      (fun t a c => CallPost u t leafSp sig l selected i a c ∧ HasPrefixes a)) :
    SimRun signImage s ideal (SignHtLeafRun.steps l)
      (fun t a c => SignHtLeafRun.Post s t p leafSp digits sig tree seed l selected i n auth₀ a c ∧ HasPrefixes a) := by
  have hTail := hRun.then_steps_var (M := 8)
    (Q := fun t a c => SignHtLeafRun.Post s t p leafSp digits sig tree seed l selected i n auth₀ a
      ((ExecCost.mk 18 18 0 0).add c) ∧ HasPrefixes a) (by
    rintro v a c ⟨hv, hpref⟩ _
    obtain ⟨w, hvw, hwPc, hwOne, hwRegs, hwMem⟩ := SignHtLeafStep.renew v hv.pc
    have hsw : RegsPreserved beforeWriteClobbers s w :=
      (hReg.trans hv.regs (fun _ x => x) (fun _ x => List.mem_cons_of_mem _ x)).trans hwRegs
        (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hswMem : MemEqOutside (SignWotsLeafPrefixRun.frame leafSp sig l) s w :=
      ((eqMem_frame hMem).trans hv.mem).trans (eqMem_frame hwMem)
    have hwSlots : ∀ nodes, a.prefixes = some nodes → ∀ j, SlotAt w (writesSlot sig j.val) (nodes j) := by
      intro nodes hNodes j
      simpa only [SlotAt, MachineState.getMem, hwMem] using hv.slots nodes hNodes j
    obtain ⟨t, hwt, htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet⟩ :=
      publish s w p leafSp digits sig tree seed l selected i n auth₀ a h hwPc
        ((hwRegs .x10 (by decide)).trans hv.low) ((hwRegs .x11 (by decide)).trans hv.high)
        hwOne hwSlots hsw hswMem (fun hn => ((eqMem_frame hMem).trans (hv.quiet hn)).trans (eqMem_frame hwMem)) layout hSp hSpNat hPlo hPhi hi hn hSigTop
    refine ⟨8, 8, t, le_rfl, hvw.trans hwt, ⟨htPc, htReady, htNode, htSlots, htRegs, htMem, htQuiet, ?_, ?_, ?_⟩, hpref⟩
    · change 18 + (c.cycles + 8) ≤ SignHtLeafRun.cycles l
      unfold SignHtLeafRun.cycles
      have hh := hv.time
      omega
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero, if_neg hNot] using hv.blocks
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero, if_neg hNot] using hv.calls)
  refine (SimRun.steps_then hSetup hTail).conseq (m₂ := SignHtLeafRun.steps l) (by unfold SignHtLeafRun.steps; omega) ?_
  rintro t a c ⟨_, ht, _, rfl⟩ _
  exact ht

private theorem step (s : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (selected i n : Nat) (auth₀ : NodeM) (rank : Fin (layerCount l))
    (h : Ready s p leafSp digits sig tree seed l selected i n auth₀)
    (hpc : s.pc = 0x23b8#64) (hi : i < 1024) (hSel : selected < 1024) (hn : 0 < n ∧ n ≤ 1024)
    (layout : Layout leafSp digits sig l) (hSp : p = leafSp + 736#64)
    (hSpNat : p.toNat = leafSp.toNat + 736) (hPlo : 0x8000 ≤ p.toNat) (hPhi : p.toNat + 160 ≤ MEMORY_BYTES)
    (hPal : p.toNat % 8 = 0) (hSigTop : sig.toNat + 24 * htL l ≤ 0x4000) (hTree : tree.toNat < 2 ^ 40)
    (hDigits : ∀ j : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (unrankWots l rank j)) :
    SimRun signImage s (SignHtLeaves.leafAt seed l tree selected auth₀ rank i) (SignHtLeafRun.steps l)
      (fun t a c => SignHtLeafRun.Post s t p leafSp digits sig tree seed l selected i n auth₀ a c ∧
        (i = selected → HasPrefixes a)) := by
  by_cases hSelected : i = selected
  · subst i
    have hValid (d : Nat) (hd : d ≤ 48) (ha : d % 8 = 0) : accessValid (p + BitVec.ofNat 64 d) 8 = true := by
      apply accessValid_of_nat <;> rw [address_toNat p d (by omega)] <;> omega
    obtain ⟨u, hsu, huPc, hu0, hu1, huReg, huMem⟩ :=
      SignHtLeafStep.reuse s p digits sig tree l selected selected n auth₀ h.state hpc
        (hValid 48 (by decide) (by decide)) h.one hi hSel
    have huRegs : RegsPreserved beforeWriteClobbers s u := huReg.mono (fun _ r => reg_mem_of_subset (by decide) r)
    have hSibling : selected ≠ selected ^^^ 1 := Ne.symm (xor_one_ne selected)
    rw [if_neg hSibling] at huPc
    have huAt := at_of_frame h.state huRegs (eqMem_frame huMem) hSp hSpNat hPhi layout.lower layout.sigHi
    obtain ⟨v, huv, hvPc, hvRa, hvSp, hvL, hvI, hvTree, hvLen, hvLast, hvD, hvSig, hvMode, hvReg, hvMem⟩ :=
      SignHtLeafStep.call u p digits sig tree leafSp l selected selected n auth₀ huAt huPc
        (hValid 32 (by decide) (by decide)) (hValid 40 (by decide) (by decide)) hSp hi hSel
    have hsv := huRegs.trans hvReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hMem := hvMem.trans huMem
    have hvSeed0 : v.getMem 0#64 = seed.1 := by simpa only [MachineState.getMem, hMem] using h.seed0
    have hvSeed1 : v.getMem 8#64 = seed.2 := by simpa only [MachineState.getMem, hMem] using h.seed1
    have hvDigits (j : Fin (htL l)) : v.getByte (digits + BitVec.ofNat 64 j.val) =
        BitVec.ofNat 8 (unrankWots l rank j) :=
      by simpa only [MachineState.getByte, MachineState.getMem, hMem] using hDigits j
    have hRun := complete_selected s v p leafSp digits sig tree seed l selected selected n auth₀ h
      (hsu.trans huv) hsv hMem layout hSp hSpNat hPlo hPhi hi hn hSigTop hSibling
      (SignHtLeaves.signedLeaf seed l selected tree rank)
    rw [SignHtLeaves.leafAt, if_neg hSibling, if_pos rfl]
    refine (hRun ?_).conseq le_rfl ?_
    · have hFull : SignWotsLeafFullRun.Args v leafSp digits sig seed l selected tree :=
        ⟨hvPc, hvSp, hvL, hvI, hvTree, hvLen, hvLast, by simpa using hvD, hvSig, hvMode, hvSeed0, hvSeed1⟩
      refine (SignWotsLeafFullRun.run v leafSp digits sig seed l selected tree hTree rank layout (by omega)
        hFull hvDigits).conseq (Nat.le_max_right ..) ?_
      intro t a c ht _
      obtain ⟨xs, he, hj⟩ := ht.slots
      exact ⟨⟨(by rw [ht.pc, hvRa] <;> decide), ht.low, ht.high, (by
        intro nodes hn' j
        exact (Option.some.inj (hn'.symm.trans he)) ▸ hj j),
        ht.regs, ht.mem, (fun hn => (hn rfl).elim), ht.time.trans (Nat.le_max_right ..),
        by simpa only [leafBlocks, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.blocks,
        by simpa only [leafCalls, SignWotsSeeds.pairCount, SignWotsLeafLoop.last, Nat.mul_comm] using ht.calls⟩,
        xs, he⟩
    · exact fun _ _ _ ht _ => ⟨ht.1, fun _ => ht.2⟩
  · refine (SignHtLeafRun.step s p leafSp digits sig tree seed l selected i n auth₀ rank h hpc hi
      hSel hn layout hSp hSpNat hPlo hPhi hPal hSigTop hTree hDigits).conseq le_rfl ?_
    exact fun _ _ _ ht _ => ⟨ht, fun he => (hSelected he).elim⟩

/-- Sweep the leaves in address order, preserving the selected WOTS
    signature and publishing each node for the first parent row. -/
theorem run (s : MachineState) (p leafSp digits sig tree : Word) (seed : Node) (l : Fin 4)
    (sel i n : Nat) (sibling : NodeM) (rank : Fin (layerCount l))
    (b : Bounds p leafSp digits sig tree l sel) (hTable : 0x8000 ≤ leafSp.toNat - 48)
    (hi : i + n ≤ 1024)
    (h : Ready s p leafSp digits sig tree seed l sel i n sibling)
    (hpc : s.pc = (if n = 0 then 0x2420#64 else 0x23b8#64))
    (hd : ∀ j : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (unrankWots l rank j)) :
    SimRun signImage s (row (SignHtLeaves.leafAt seed l tree sel sibling rank) n i)
      (SignHtLeafRun.steps l * n) (fun t a c => Post s t p leafSp digits sig tree seed l sel i n sibling a c ∧
      ∀ j : Fin n, i + j.val = sel → HasPrefixes (a j)) := by
  induction n generalizing s i with
  | zero =>
    simp only [row, Nat.mul_zero]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hpc, by simpa only [Nat.add_zero] using h, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp [queried], by simp [queried]⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    let f := SignHtLeaves.leafAt seed l tree sel sibling rank
    let tail (a : SignHtLeaves.Leaf l) := Fin.cons (α := fun _ : Fin (n + 1) => SignHtLeaves.Leaf l) a <$>
      row f n (i + 1)
    have hStep := step s p leafSp digits sig tree seed l sel i (n + 1) sibling rank h
      (by simpa using hpc) (by omega) b.selectedLt ⟨by omega, by omega⟩ b.wots b.stack b.stackNat
      b.stackLo b.stackHi b.stackAlign b.sigTop b.treeBits hd
    have hRun := hStep.bind (ideal₂ := tail) (m₂ := SignHtLeafRun.steps l * n) (by
      rintro u a c ⟨hu, _⟩ _
      apply SimRun.map
      refine ih u (i + 1) (by omega) hu.next ?_ ?_
      · rw [hu.pc]
        by_cases hz : n = 0
        · rw [if_pos hz, if_pos (by omega)]
        · rw [if_neg hz, if_neg (by omega)]
      · intro j
        exact (keep_digits b (by omega) (step_frame hu) j).trans (hd j))
    rw [show row f (n + 1) i = (f i >>= tail) from by
      simp only [row, tail, map_eq_bind_pure_comp, Function.comp_def]]
    refine hRun.conseq (by rw [Nat.mul_succ, Nat.add_comm]) ?_
    rintro t ys c ⟨u, a, c₁, c₂, ⟨hu, hup⟩, _, ⟨rest, ⟨ht, htp⟩, rfl⟩, _, rfl⟩ _
    refine ⟨⟨ht.pc, by simpa only [show i + (n + 1) = i + 1 + n by omega] using ht.ready,
      ?_, ?_, hu.regs.trans ht.regs (fun _ x => x) (fun _ x => x),
      (extend (step_frame hu) le_rfl (by omega)).trans (extend ht.mem (by omega) (by omega)), ?_, ?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.val_zero, Fin.cons_zero, Nat.add_zero] using
          keep_node b ht.mem (by omega) hTable hu.node
      · simpa only [Fin.val_succ, Fin.cons_succ, show i + (k.val + 1) = i + 1 + k.val by omega] using ht.nodes k
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj ns hn
        exact keep_slots b ht.mem (by simp only [Fin.val_zero, Nat.add_zero] at hj; omega) (hu.slots ns hn)
      · intro hj ns hn
        exact ht.slots k (by simp only [Fin.val_succ] at hj; omega) ns hn
    · have h₁ := hu.time
      have h₂ := ht.time
      change c₁.cycles + c₂.cycles ≤ SignHtLeafRun.cycles l * (n + 1)
      rw [Nat.mul_succ]
      omega
    · change c₁.blocks + c₂.blocks = _
      rw [hu.blocks, ht.blocks]
      exact skip_cost_step _ _ _ _
    · change c₁.calls + c₂.calls = _
      rw [hu.calls, ht.calls]
      exact skip_cost_step _ _ _ _
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        exact hup (by simpa only [Fin.val_zero, Nat.add_zero] using hj)
      · intro hj
        exact htp k (by simp only [Fin.val_succ] at hj; omega)

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteLeafRow
