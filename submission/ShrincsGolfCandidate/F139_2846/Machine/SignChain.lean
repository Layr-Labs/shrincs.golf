import ShrincsGolfCandidate.F139_2846.Machine.SignChainReturn
import ShrincsGolfCandidate.F139_2846.Machine.SignChainSetup
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
open ShrincsGolfCandidate.F139_2846.Machine.SignChainSetup
open ShrincsGolfCandidate.F139_2846.Machine.SignChainQuery (request)

set_option maxRecDepth 8000

/-- Equal chain counters take the direct copy path. -/
theorem empty (s : MachineState) (p q sp base stride tree : Word) (start : Nat)
    (node : NodeC) (hpc : s.pc = sign_pc_chain) (hp : SlotValid p) (hq : SlotValid q)
    (hstart : start ≤ 70) (harg : Args s p q sp base stride tree start start node) :
    ∃ t, Steps signImage s 10 10 t ∧ SlotAt t q node := by
  obtain ⟨u, hsu, huPc, huArgs, huP, huQ, _, _⟩ :=
    dispatch s p q sp base stride tree start start node hpc hstart le_rfl harg
  have hp' : u.pc = 0x32e0#64 := by simpa only [if_true] using huPc
  obtain ⟨t, hut, _, htSlot, _, _⟩ :=
    SignChainReturn.copy u p q node hp hq hp' huP huQ huArgs.slot
  exact ⟨t, hsu.trans hut, htSlot⟩

def frame (p q sp : Word) : List (Nat × Nat) :=
  setupRanges sp ++ SignChainLoop.workRanges p ++ [(q.toNat, q.toNat + 24)]

structure Post (s t : MachineState) (p q sp : Word) (node : NodeC) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  slot : SlotAt t q node
  regs : RegsPreserved callerClobbers s t
  mem : MemEqOutside (frame p q sp) s t

/-- The nonempty chain call runs the shared loop, restores its saved register
    and stack pointer, and copies the resulting node to the requested slot. -/
theorem full (s : MachineState) (p q sp base stride tree : Word) (hdr : Nat → Word)
    (start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hq : SlotValid q) (hsp : accessValid (saved sp) 8 = true)
    (hlo : 0x1320 ≤ (saved sp).toNat)
    (hsep : (saved sp).toNat < p.toNat ∨ p.toNat + 24 ≤ (saved sp).toNat)
    (hlt : start < stop) (hstop : stop ≤ 70) (hpc : s.pc = sign_pc_chain)
    (harg : Args s p q sp base stride tree start stop node)
    (hfirst : base + stride * BitVec.ofNat 64 start = hdr start)
    (hheader : ∀ i, start ≤ i → i < stop → (hdr i).toNat < 2 ^ 60)
    (hstride : ∀ i, start ≤ i → i < stop → hdr i + stride = hdr (i + 1)) :
    SimRun signImage s (VerifyBgsRound.chain (fun i => request (hdr i) tree) start node (stop - start))
      (28 + 35 * (stop - start))
      (fun t x c => Post s t p q sp x ∧ c = ⟨28 + 35 * (stop - start), 31 + 173 * (stop - start),
        stop - start, stop - start⟩) := by
  obtain ⟨u, hsu, huPc, huArgs, huP, huQ, huReg, huMem⟩ :=
    dispatch s p q sp base stride tree start stop node hpc hstop (by omega) harg
  have huPc' : u.pc = 0x320c#64 := by simpa only [if_neg (Nat.ne_of_lt hlt)] using huPc
  obtain ⟨v, huv, hvPc, hvState, hvSp, hvSave, hvReg, hvMem⟩ :=
    setup u p q sp base stride tree start stop node hp hsp hlo hsep hlt hstop huPc' huArgs huP
  rw [hfirst] at hvState
  have hLoop := SignChainLoop.loop p tree stride hdr (stop - start) start node v hp (by omega)
    (fun i h₁ h₂ => hheader i h₁ (by omega)) (fun i h₁ h₂ => hstride i h₁ (by omega))
    (by simpa only [if_neg (show stop - start ≠ 0 by omega)] using hvPc) hvState
  have hDone := hLoop.then_steps_var (M := 9)
    (Q := fun t x c => Post s t p q sp x ∧ c = ⟨35 * (stop - start) + 9,
      173 * (stop - start) + 9, stop - start, stop - start⟩) (by
    rintro w x c ⟨hwPc, hwSlot, hwReg, hwMem, rfl⟩ _
    have hsKeep : w.getMem (saved sp) = v.getMem (saved sp) := hwMem _ (by
      intro r hr
      simp only [SignChainLoop.workRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inr (Nat.le_trans (by omega : 0x1040 ≤ 0x1320) hlo)
      · exact Or.inr (Nat.le_trans (by omega : 0x11a0 ≤ 0x1320) hlo)
      · exact hsep)
    obtain ⟨y, hwy, hyPc, hySp, hySave, hyReg, hyMem⟩ := SignChainReturn.restore w sp
      (s.getReg .x8) hsp hwPc ((hwReg .x2 (by decide)).trans hvSp)
      (hsKeep.trans (hvSave.trans (huReg .x8 (by decide))))
    have hyP : y.getReg .x17 = p :=
      (hyReg .x17 (by decide)).trans ((hwReg .x17 (by decide)).trans hvState.ptr)
    have hyQ : y.getReg .x6 = q :=
      (hyReg .x6 (by decide)).trans ((hwReg .x6 (by decide)).trans ((hvReg .x6 (by decide)).trans huQ))
    obtain ⟨t, hyt, htPc, htSlot, htReg, htMem⟩ := SignChainReturn.copy y p q x hp hq hyPc hyP hyQ
      (by simpa only [SlotAt, hyMem] using hwSlot)
    have hyRa : y.getReg .x1 = s.getReg .x1 :=
      (hyReg .x1 (by decide)).trans ((hwReg .x1 (by decide)).trans
        ((hvReg .x1 (by decide)).trans (huReg .x1 (by decide))))
    have hRegs : RegsPreserved callerClobbers s t := by
      intro r hr
      have htc : r ∉ [.x10, .x11, .x12] := fun hm => hr (reg_mem_of_subset (by decide) hm)
      rw [htReg r htc]
      by_cases h₂ : r = .x2
      · subst r
        exact hySp.trans harg.stack.symm
      by_cases h₈ : r = .x8
      · subst r
        exact hySave
      have hyc : r ∉ [.x2, .x8] := by simp [h₂, h₈]
      have hwc : r ∉ SignChainLoop.clobbers := by
        intro hm
        have hSub : r ∈ .x8 :: callerClobbers := reg_mem_of_subset (by decide) hm
        exact (List.mem_cons.mp hSub).elim h₈ hr
      have hvc : r ∉ setupClobbers := by
        intro hm
        have hSub : r ∈ .x2 :: callerClobbers := reg_mem_of_subset (by decide) hm
        exact (List.mem_cons.mp hSub).elim h₂ hr
      have huc : r ∉ [.x6, .x17] := fun hm => hr (reg_mem_of_subset (by decide) hm)
      rw [hyReg r hyc, hwReg r hwc, hvReg r hvc, huReg r huc]
    have hMem : MemEqOutside (frame p q sp) s t := by
      intro a ha
      have h' : MemEqOutside [(q.toNat, q.toNat + 24)] w t :=
        fun b hb => (htMem b hb).trans (hyMem b)
      have hm := (hvMem.append hwMem).append h'
      exact (hm a ha).trans (by simp only [MachineState.getMem, huMem])
    exact ⟨9, 9, t, le_rfl, hwy.trans hyt, ⟨htPc.trans (congrArg (· &&& ~~~1#64) hyRa),
      htSlot, hRegs, hMem⟩, rfl⟩)
  refine (SimRun.steps_then (hsu.trans huv) hDone).conseq (by omega) ?_
  rintro t x c ⟨d, ⟨ht, rfl⟩, _, rfl⟩ _
  refine ⟨ht, ?_⟩
  have hsteps : 19 + (35 * (stop - start) + 9) = 28 + 35 * (stop - start) := by omega
  have hcycles : 22 + (173 * (stop - start) + 9) = 31 + 173 * (stop - start) := by omega
  simp only [ExecCost.add, Nat.zero_add, hsteps, hcycles]

/-- The equal-counter path copies the node and restores control to the caller. -/
theorem empty_steps (s : MachineState) (p q sp base stride tree : Word) (start : Nat)
    (node : NodeC) (hpc : s.pc = sign_pc_chain) (hp : SlotValid p) (hq : SlotValid q)
    (hstart : start ≤ 70) (harg : Args s p q sp base stride tree start start node) :
    ∃ t, Steps signImage s 10 10 t ∧ Post s t p q sp node := by
  obtain ⟨u, hsu, huPc, huArgs, huP, huQ, huReg, huMem⟩ :=
    dispatch s p q sp base stride tree start start node hpc hstart le_rfl harg
  have hp' : u.pc = 0x32e0#64 := by simpa only [if_true] using huPc
  obtain ⟨t, hut, htPc, htSlot, htReg, htMem⟩ :=
    SignChainReturn.copy u p q node hp hq hp' huP huQ huArgs.slot
  have hRa := huReg .x1 (by decide)
  refine ⟨t, hsu.trans hut, ⟨by rw [htPc, hRa], htSlot, huReg.trans htReg
    (fun _ h => reg_mem_of_subset (by decide) h) (fun _ h => reg_mem_of_subset (by decide) h), ?_⟩⟩
  intro a ha
  have h := htMem a (fun r hr => ha r (by simp [frame, hr]))
  exact h.trans (by simp only [MachineState.getMem, huMem])

/-- The zero-length chain returns to its caller without an oracle query. -/
theorem empty_run (s : MachineState) (p q sp base stride tree : Word) (start : Nat)
    (node : NodeC) (hpc : s.pc = sign_pc_chain) (hp : SlotValid p) (hq : SlotValid q)
    (hstart : start ≤ 70) (harg : Args s p q sp base stride tree start start node) :
    SimRun signImage s (pure node) 10
      (fun t x c => Post s t p q sp x ∧ c = ⟨10, 10, 0, 0⟩) := by
  obtain ⟨t, ht, hpost⟩ := empty_steps s p q sp base stride tree start node hpc hp hq hstart harg
  refine (SimRun.of_steps_val node ht).conseq le_rfl ?_
  rintro w x c ⟨rfl, rfl, rfl⟩ _
  exact ⟨hpost, rfl⟩

private theorem wots_chain (l : Fin 4) (lf ch : Nat) (tree : Word)
    (start n : Nat) (node : NodeC) :
    VerifyBgsRound.chain (fun i => request (w0WotsStep l.val lf ch i) tree) start node n =
      VerifyHtIdeal.chain l lf ch tree start node n := by
  induction n generalizing start node with
  | zero => rfl
  | succ n ih =>
    simp only [VerifyBgsRound.chain, VerifyHtIdeal.chain, ih] <;> rfl

/-- Run one segment of a WOTS chain with the WOTS query encoding. -/
theorem wots (s : MachineState) (p q sp : Word) (l : Fin 4) (lf ch : Nat) (tree : Word)
    (start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hq : SlotValid q) (hsp : accessValid (saved sp) 8 = true)
    (hlo : 0x1320 ≤ (saved sp).toNat)
    (hsep : (saved sp).toNat < p.toNat ∨ p.toNat + 24 ≤ (saved sp).toNat)
    (hstart : start ≤ stop) (hstop : stop ≤ 70) (hpc : s.pc = sign_pc_chain)
    (harg : Args s p q sp (w0WotsStep l.val lf ch 0) 0x100000000#64 tree start stop node) :
    SimRun signImage s (VerifyHtIdeal.chain l lf ch tree start node (stop - start))
      (28 + 35 * (stop - start)) (fun t x c =>
        Post s t p q sp x ∧ c.cycles ≤ 31 + 173 * (stop - start) ∧
        c.blocks = stop - start ∧ c.calls = stop - start) := by
  by_cases he : start = stop
  · subst stop
    simp only [Nat.sub_self, VerifyHtIdeal.chain, Nat.mul_zero, Nat.add_zero]
    refine (empty_run s p q sp _ _ tree start node hpc hp hq hstop harg).conseq (by decide) ?_
    rintro t x c ⟨ht, rfl⟩ _
    exact ⟨ht, by decide, rfl, rfl⟩
  have hl := l.isLt
  have interval (i : Nat) (hi : i ≤ 70) : i % 256 = i := Nat.mod_eq_of_lt (by omega)
  have offset (i : Nat) :
      (0x100000000#64 : Word) * BitVec.ofNat 64 i = BitVec.ofNat 64 (2 ^ 32 * i) := by
    change BitVec.ofNat 64 (2 ^ 32) * BitVec.ofNat 64 i = _
    rw [← BitVec.ofNat_mul]
  have base (i : Nat) (hi : i ≤ 70) :
      w0WotsStep l.val lf ch 0 + 0x100000000#64 * BitVec.ofNat 64 i =
        w0WotsStep l.val lf ch i := by
    rw [offset]
    unfold w0WotsStep
    rw [bv_ofNat_add, interval i hi] <;> rfl
  rw [← wots_chain]
  refine (full s p q sp _ _ tree (w0WotsStep l.val lf ch) start stop node hp hq hsp hlo hsep
    (by omega) hstop hpc harg (base start (by omega)) ?_ ?_).conseq le_rfl ?_
  · intro i _ hi
    have hc := Nat.mod_lt ch (by decide : 0 < 256)
    have hf := Nat.mod_lt lf (by decide : 0 < 4096)
    have hm := Nat.mod_lt l.val (by decide : 0 < 16)
    unfold w0WotsStep
    rw [interval i (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro i _ hi
    unfold w0WotsStep
    rw [interval i (by omega), interval (i + 1) (by omega),
      show (0x100000000#64 : Word) = BitVec.ofNat 64 (2 ^ 32) from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rintro t x c ⟨ht, rfl⟩ _
    exact ⟨ht, le_rfl, rfl, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignChain
