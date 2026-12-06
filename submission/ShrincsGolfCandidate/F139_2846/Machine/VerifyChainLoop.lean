import ShrincsGolfCandidate.F139_2846.Machine.VerifyChainQuery
import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyChainQuery
open ShrincsGolfCandidate.F139_2846.Machine.VerifyChainAdvance

abbrev workRanges (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + 24)]

abbrev clobbers : List Reg := [.x5, .x8, .x10, .x11, .x15, .x13, .x28, .x29, .x30, .x31]

structure LoopState (s : MachineState) (p header stride tree counter : Word) (node : NodeC) : Prop where
  ptr : s.getReg .x17 = p
  request : s.getReg .x7 = 0x1000#64
  answer : s.getReg .x12 = 0x1180#64
  radix : s.getReg .x16 = 139#64
  stride_word : s.getReg .x14 = stride
  header_word : s.getReg .x15 = header
  counter_word : s.getReg .x13 = counter
  node_slot : SlotAt s p node
  bit : s.getReg .x10 = (chainSlot node).2.2
  padding : Padded s tree

private theorem padding_frame {p tree : Word} {s t : MachineState} (hp : SlotValid p)
    (h : MemEqOutside [(p.toNat, p.toNat + 24)] s t) (hPad : Padded s tree) : Padded t tree := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hPad
  have hw (w : Word) (hw : w.toNat < 0x1320) : t.getMem w = s.getMem w := h w (by
    intro rng hr
    have he := List.mem_singleton.mp hr
    subst rng
    exact .inl (lt_of_lt_of_le hw hp.1))
  exact ⟨(hw _ (by decide)).trans h0, (hw _ (by decide)).trans h1,
    (hw _ (by decide)).trans h2, (hw _ (by decide)).trans h3, (hw _ (by decide)).trans h4⟩

private theorem iteration (s : MachineState) (p header stride tree counter : Word) (node : NodeC)
    (hp : SlotValid p) (hpc : s.pc = 0x2958#64) (hlim : header.toNat < 2 ^ 60)
    (h : LoopState s p header stride tree counter node) :
    SimRun verifyImage s (qQuery (request header tree node)) 35 (fun t a c =>
      t.pc = (if decrementCounter counter = 0 then 0x29e4#64 else 0x2958#64) ∧
      LoopState t p (header + stride) stride tree (decrementCounter counter) (loNodeC a) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (workRanges p) s t ∧ c = ⟨35, 173, 1, 1⟩) := by
  refine (hash_step s p header tree node hpc hp h.node_slot h.padding h.ptr h.request h.answer
    h.header_word hlim h.bit).then_steps_var (M := 24) ?_
  rintro t a c ⟨htPc, ⟨ha0, ha1, ha2, ha3⟩, htPad, htReg, htMem, rfl⟩ _
  obtain ⟨u, hstep, huPc, huSlot, huBit, huCtr, huHdr, huReg, huMem⟩ :=
    advance t p counter header stride a htPc hp
      ((htReg .x17 (by decide)).trans h.ptr) ((htReg .x7 (by decide)).trans h.request)
      ((htReg .x16 (by decide)).trans h.radix) ((htReg .x14 (by decide)).trans h.stride_word)
      ((htReg .x13 (by decide)).trans h.counter_word) ((htReg .x15 (by decide)).trans h.header_word)
      ha0 ha1 ha2 ha3
  have hRu : RegsPreserved clobbers s u :=
    htReg.trans huReg (by intro r hr; simp at hr ⊢; tauto) (fun _ hr => hr)
  have hM₁ : MemEqOutside (workRanges p) s t := htMem.mono (by
    intro w hw rng hr
    apply hw rng
    simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact hr.imp_right Or.inl)
  have hM₂ : MemEqOutside (workRanges p) t u := huMem.mono (by
    intro w hw rng hr
    apply hw rng
    simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact Or.inr (Or.inr hr))
  refine ⟨24, 33, u, le_rfl, hstep, huPc, ?_, hRu, hM₁.trans hM₂, rfl⟩
  exact ⟨(hRu .x17 (by decide)).trans h.ptr, (hRu .x7 (by decide)).trans h.request,
    (hRu .x12 (by decide)).trans h.answer, (hRu .x16 (by decide)).trans h.radix,
    (hRu .x14 (by decide)).trans h.stride_word, huHdr, huCtr, huSlot, huBit,
    padding_frame hp huMem htPad⟩

private theorem counter_next (n : Nat) (hn : n < 70) :
    decrementCounter (BitVec.ofNat 64 (n + 1)) = BitVec.ofNat 64 n := by
  interval_cases n <;> decide

private theorem counter_zero (n : Nat) (hn : n ≤ 70) :
    (BitVec.ofNat 64 n = (0 : Word)) ↔ n = 0 := by
  interval_cases n <;> decide

/-- Run the common BGS and WOTS chain body up to its return block. The caller
    instantiates the step header and shows that a stride advances it. -/
theorem loop (p tree stride : Word) (hdr : Nat → Word) (remaining st : Nat)
    (node : NodeC) (s : MachineState) (hp : SlotValid p) (hlen : remaining ≤ 70)
    (hheader : ∀ i, st ≤ i → i < st + remaining → (hdr i).toNat < 2 ^ 60)
    (hstride : ∀ i, st ≤ i → i < st + remaining → hdr i + stride = hdr (i + 1))
    (hpc : s.pc = (if remaining = 0 then 0x29e4#64 else 0x2958#64))
    (hLoop : LoopState s p (hdr st) stride tree (BitVec.ofNat 64 remaining) node) :
    SimRun verifyImage s (VerifyBgsRound.chain (fun i => request (hdr i) tree) st node remaining)
      (35 * remaining) (fun t endNode c => t.pc = 0x29e4#64 ∧ SlotAt t p endNode ∧
        RegsPreserved clobbers s t ∧ MemEqOutside (workRanges p) s t ∧
        c = ⟨35 * remaining, 173 * remaining, remaining, remaining⟩) := by
  induction remaining generalizing st node s with
  | zero =>
    refine (SimRun.of_steps_val node (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hLoop.node_slot, RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl⟩
  | succ n ih =>
    have hctr := counter_next n (by omega)
    have hzero := counter_zero n (by omega)
    have hstep := iteration s p (hdr st) stride tree (BitVec.ofNat 64 (n + 1)) node hp
      (by simpa using hpc) (hheader st le_rfl (by omega)) hLoop
    let tail := fun a => VerifyBgsRound.chain (fun i => request (hdr i) tree) (st + 1) (loNodeC a) n
    have hc := hstep.bind (ideal₂ := tail) (m₂ := 35 * n) (by
      rintro t a c ⟨htPc, hstate, _, _, _⟩ _
      rw [hstride st le_rfl (by omega), hctr] at hstate
      exact ih (st + 1) (loNodeC a) t (by omega)
        (fun i hi hj => hheader i (by omega) (by omega))
        (fun i hi hj => hstride i (by omega) (by omega))
        (by simpa only [hctr, hzero] using htPc) hstate)
    refine hc.conseq (by omega) ?_
    rintro t endNode c ⟨u, a, c₁, c₂, ⟨_, _, hReg, hMem, rfl⟩, _,
      ⟨htPc, htSlot, htReg, htMem, rfl⟩, _, rfl⟩ _
    refine ⟨htPc, htSlot, hReg.trans htReg (fun _ h => h) (fun _ h => h), hMem.trans htMem, ?_⟩
    simp [ExecCost.add, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop
