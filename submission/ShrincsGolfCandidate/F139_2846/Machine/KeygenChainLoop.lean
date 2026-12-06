import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainAdvance
import ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChainLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainAdvance

abbrev workRanges (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + 24)]

abbrev changedRegisters : List Reg :=
  [.x5, .x8, .x10, .x11, .x13, .x16, .x28, .x29, .x30, .x31]

structure LoopState (s : MachineState) (p header counter : Word) (n : NodeC) : Prop where
  ptr : s.getReg .x14 = p
  request : s.getReg .x17 = 0x1000#64
  answer : s.getReg .x12 = 0x1180#64
  radix : s.getReg .x6 = 139#64
  stride : s.getReg .x7 = 0x100000000#64
  hdr : s.getReg .x13 = header
  ctr : s.getReg .x16 = counter
  slot : SlotAt s p n
  bit : s.getReg .x10 = (chainSlot n).2.2
  padding : QueryPadded s

private theorem padding_frame {p : Word} {s t : MachineState} (hp : SlotValid p)
    (h : MemEqOutside [(p.toNat, p.toNat + 24)] s t) (hPad : QueryPadded s) :
    QueryPadded t := by
  have hl := hp.1
  obtain ⟨h0, h1, h2, h3, h4⟩ := hPad
  have hw (w : Word) (hw : w.toNat < 0x1320) : t.getMem w = s.getMem w :=
    h w (by
      intro rng hr
      have he := List.mem_singleton.mp hr
      subst rng
      exact .inl (lt_of_lt_of_le hw hl))
  exact ⟨(hw _ (by decide)).trans h0, (hw _ (by decide)).trans h1,
    (hw _ (by decide)).trans h2, (hw _ (by decide)).trans h3, (hw _ (by decide)).trans h4⟩

private theorem iteration (s : MachineState) (p : Word) (node : NodeC)
    (lf ch st : Nat) (counter : Word) (hp : SlotValid p) (hpc : s.pc = 0x1464#64)
    (h : LoopState s p (w0WotsStep 3 lf ch st) counter node) :
    SimRun keygenImage s (qQuery (reqWotsStep 3 lf ch st 0 node)) 35
      (fun t a c =>
        t.pc = (if incrementCounter counter = 0 then 0x14f0#64 else 0x1464#64) ∧
        LoopState t p (w0WotsStep 3 lf ch st + 0x100000000#64)
          (incrementCounter counter) (loNodeC a) ∧
        RegsPreserved changedRegisters s t ∧ MemEqOutside (workRanges p) s t ∧
        c = ⟨35, 173, 1, 1⟩) := by
  have hHash := hash_step s p node lf ch st hpc hp h.slot h.padding h.ptr h.request h.answer h.hdr h.bit
  refine hHash.then_steps_var (M := 24) ?_
  rintro t a c ⟨htpc, ha0, ha1, ha2, ha3, hreg, hPad, hMem, rfl⟩ _
  obtain ⟨u, hstep, hupc, huSlot, huBit, huCtr, huHdr, huReg, huMem⟩ :=
    advance t p counter (w0WotsStep 3 lf ch st) a htpc hp
      ((hreg .x14 (by decide)).trans h.ptr) ((hreg .x17 (by decide)).trans h.request)
      ((hreg .x6 (by decide)).trans h.radix) ((hreg .x7 (by decide)).trans h.stride)
      ((hreg .x16 (by decide)).trans h.ctr) ((hreg .x13 (by decide)).trans h.hdr)
      ha0 ha1 ha2 ha3
  have hRu : RegsPreserved changedRegisters s u :=
    hreg.trans huReg (by intro r hr; simp at hr ⊢; tauto) (fun _ hr => hr)
  have hM₁ : MemEqOutside (workRanges p) s t := hMem.mono (by
    intro w hw rng hr
    apply hw rng
    simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact hr.imp_right Or.inl)
  have hM₂ : MemEqOutside (workRanges p) t u := huMem.mono (by
    intro w hw rng hr
    apply hw rng
    simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact Or.inr (Or.inr hr))
  have hMu := hM₁.trans hM₂
  refine ⟨24, 33, u, le_rfl, hstep, hupc, ?_, hRu, hMu, rfl⟩
  exact ⟨(hRu .x14 (by decide)).trans h.ptr, (hRu .x17 (by decide)).trans h.request,
    (hRu .x12 (by decide)).trans h.answer, (hRu .x6 (by decide)).trans h.radix,
    (hRu .x7 (by decide)).trans h.stride, huHdr, huCtr, huSlot, huBit,
    padding_frame hp huMem hPad⟩

private theorem header_next (lf ch st : Nat) (hs : st + 1 < 256) :
    w0WotsStep 3 lf ch st + 0x100000000#64 = w0WotsStep 3 lf ch (st + 1) := by
  unfold w0WotsStep
  rw [show (0x100000000#64 : Word) = BitVec.ofNat 64 (2 ^ 32) from rfl, bv_ofNat_add,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega : st < 256)]
  apply congrArg (BitVec.ofNat 64)
  omega

private theorem counter_next (n : Nat) (hn : n < 69) :
    incrementCounter (-BitVec.ofNat 64 (n + 1)) = -BitVec.ofNat 64 n := by
  interval_cases n <;> decide

private theorem counter_zero (n : Nat) (hn : n ≤ 69) :
    (-BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  interval_cases n <;> decide

/-- Execute the remaining steps of a keygen WOTS chain. The loop overwrites
    its three-word node slot and preserves the caller's stack. -/
theorem loop (p : Word) (lf ch remaining st : Nat) (node : NodeC) (s : MachineState)
    (hp : SlotValid p) (hlen : st + remaining ≤ 69)
    (hpc : s.pc = (if remaining = 0 then 0x14f0#64 else 0x1464#64))
    (hLoop : LoopState s p (w0WotsStep 3 lf ch st) (-BitVec.ofNat 64 remaining) node) :
    SimRun keygenImage s (KeygenIdeal.chain lf ch st node remaining) (35 * remaining)
      (fun t endNode c => t.pc = 0x14f0#64 ∧ SlotAt t p endNode ∧
        RegsPreserved changedRegisters s t ∧ MemEqOutside (workRanges p) s t ∧
        c = ⟨35 * remaining, 173 * remaining, remaining, remaining⟩) := by
  induction remaining generalizing st node s with
  | zero =>
    refine (SimRun.of_steps_val node (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hLoop.slot, RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl⟩
  | succ n ih =>
    have hnext := header_next lf ch st (by omega)
    have hctr := counter_next n (by omega)
    have hzero : (-BitVec.ofNat 64 n = (0 : Word)) ↔ n = 0 := counter_zero n (by omega)
    have hstep := iteration s p node lf ch st (-BitVec.ofNat 64 (n + 1)) hp (by simpa using hpc) hLoop
    let tail := fun a => KeygenIdeal.chain lf ch (st + 1) (loNodeC a) n
    have hrun := hstep.bind (ideal₂ := tail) (m₂ := 35 * n) (by
      rintro t a c ⟨htpc, hL, _, _, _⟩ _
      rw [hnext, hctr] at hL
      exact ih (st + 1) (loNodeC a) t (by omega)
        (by simpa only [hctr, hzero] using htpc) hL)
    refine hrun.conseq (by omega) ?_
    rintro t endNode c ⟨u, a, c₁, c₂, ⟨_, _, hReg, hMem, rfl⟩, _,
      ⟨htpc, htSlot, htReg, htMem, rfl⟩, _, rfl⟩ _
    refine ⟨htpc, htSlot, hReg.trans htReg (fun _ h => h) (fun _ h => h), hMem.trans htMem, ?_⟩
    simp [ExecCost.add, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChainLoop
