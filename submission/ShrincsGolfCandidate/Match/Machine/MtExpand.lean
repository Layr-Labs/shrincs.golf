import ShrincsGolfCandidate.Match.Machine.NibbleTail

/-! The relocatable mask and correction loop shared by signer and verifier startup. -/

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

@[local simp] private theorem pcReg (s : MachineState) (p q : Word) (r : Reg) (v : Word) :
    ((s.setPC p).setReg r v).setPC q = (s.setReg r v).setPC q := by cases r <;> rfl

@[local simp] private theorem pcPC (s : MachineState) (p q : Word) :
    (s.setPC p).setPC q = s.setPC q := rfl

@[local simp] private theorem regReg (s : MachineState) (r : Reg) (v w : Word) :
    (s.setReg r v).setReg r w = s.setReg r w := by
  cases s
  cases r <;> simp [MachineState.setReg] <;> funext i <;> split <;> simp_all

attribute [local simp] getByte_setPC getByte_setReg

def eventCode : List (BitVec 32) :=
  [0x01d31c63#32, 0x00054383#32, 0x007e0e33#32, 0x00154e83#32, 0x01d30eb3#32, 0x00250513#32]

def eventWrite (s : MachineState) : MachineState :=
  let event := s.getReg .x10
  let delta := (s.getByte event).zeroExtend 64
  let gap := (s.getByte (event + 1#64)).zeroExtend 64
  let s := (s.setReg .x7 delta).setReg .x28 (s.getReg .x28 + delta)
  let s := (s.setReg .x29 (s.getReg .x6 + gap)).setReg .x10 (event + 2#64)
  s.setPC (s.pc + 24#64)

theorem skipEvent {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (hskip : s.getReg .x6 ≠ s.getReg .x29) :
    PSteps img P s 1 1 (s.setPC (pc + 24#64)) := by
  have hf : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  refine PSteps.step hf ?_ trivial (by rw [hpc]; simpa using hP 0 (by decide)) (PSteps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hskip, hpc, signExtend13]

theorem applyEvent {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (hevent : s.getReg .x6 = s.getReg .x29)
    (hdelta : accessValid (s.getReg .x10) 1 = true)
    (hgap : accessValid (s.getReg .x10 + 1#64) 1 = true)
    (hlo : VM_HI ≤ (s.getReg .x10).toNat) (hsrc : (s.getReg .x10).toNat + 2 ≤ MEMORY_BYTES) :
    PSteps img P s 6 6 (eventWrite s) := by
  let s1 := s.setPC (pc + 4#64)
  have f0 : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  have st0 : PSteps img P s 1 1 s1 := by
    refine PSteps.step f0 ?_ trivial (by rw [hpc]; simpa using hP 0 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hevent, hpc, s1]
  let event := s.getReg .x10
  let delta := (s.getByte event).zeroExtend 64
  let gap := (s.getByte (event + 1#64)).zeroExtend 64
  let s2 := (s.setReg .x7 delta).setPC (pc + 8#64)
  have f1 : fetch img s1 = some (.base (.LBU .x7 .x10 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 _ rfl s1 (by rfl)]; rfl
  have st1 : PSteps img P s1 1 1 s2 := by
    have hvalid : accessValid (s1.getReg .x10 + signExtend12 0#12) 1 = true := by
      simpa [s1, signExtend12] using hdelta
    simpa [s1, s2, delta, event, signExtend12, BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 from rfl] using PSteps.of_lbu (P := P) (by simp [s1]; exact hP 1 (by decide)) f1 hvalid (by simp [s1, signExtend12]; exact Or.inr hlo)
  let s3 := ((s.setReg .x7 delta).setReg .x28 (s.getReg .x28 + delta)).setPC (pc + 12#64)
  have f2 : fetch img s2 = some (.base (.ADD .x28 .x28 .x7)) := by
    rw [CodeAt.fetch_at hcode 2 _ rfl s2 (by rfl)]; rfl
  have st2 : PSteps img P s2 1 1 s3 := by
    refine PSteps.step f2 ?_ trivial (by simp [s2]; exact hP 2 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s2, s3, pc_add_const pc 8#64 4#64 12#64 rfl]
  let s4 := (s3.setReg .x29 gap).setPC (pc + 16#64)
  have f3 : fetch img s3 = some (.base (.LBU .x29 .x10 1#12)) := by
    rw [CodeAt.fetch_at hcode 3 _ rfl s3 (by rfl)]; rfl
  have st3 : PSteps img P s3 1 1 s4 := by
    have hvalid : accessValid (s3.getReg .x10 + signExtend12 1#12) 1 = true := by
      simpa [s3, signExtend12] using hgap
    simpa [s4, s3, gap, event, signExtend12, pc_add_const pc 12#64 4#64 16#64 rfl] using PSteps.of_lbu (P := P) (by simp [s3]; exact hP 3 (by decide)) f3 hvalid (by simp [s3, signExtend12]; exact Or.inr (by rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl]; unfold MEMORY_BYTES at hsrc; omega))
  let s5 := (s3.setReg .x29 (s.getReg .x6 + gap)).setPC (pc + 20#64)
  have f4 : fetch img s4 = some (.base (.ADD .x29 .x6 .x29)) := by
    rw [CodeAt.fetch_at hcode 4 _ rfl s4 (by rfl)]; rfl
  have st4 : PSteps img P s4 1 1 s5 := by
    refine PSteps.step f4 ?_ trivial (by simp [s4]; exact hP 4 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s4, s5, s3, pc_add_const pc 16#64 4#64 20#64 rfl]
  have f5 : fetch img s5 = some (.base (.ADDI .x10 .x10 2#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ rfl s5 (by rfl)]; rfl
  have st5 : PSteps img P s5 1 1 (eventWrite s) := by
    refine PSteps.step f5 ?_ trivial (by simp [s5]; exact hP 5 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s5, s3, eventWrite,
      signExtend12, event, delta, gap, hpc, pc_add_const pc 20#64 4#64 24#64 rfl]
  exact (((((st0.trans st1).trans st2).trans st3).trans st4).trans st5)

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

def eventAddr : Nat → Nat
  | 0 => 0xffe5ab
  | 1 => 0xffe6aa
  | 2 => 0xffe70e
  | 3 => 0xffe7a0
  | 4 => 0xffe7b8
  | 5 => 0xffe7ce
  | 6 => 0xffe7e0
  | _ => 0xffe803

def cursor (addr : Nat) : Nat :=
  if addr ≤ eventAddr 0 then 0
  else if addr ≤ eventAddr 1 then 1
  else if addr ≤ eventAddr 2 then 2
  else if addr ≤ eventAddr 3 then 3
  else if addr ≤ eventAddr 4 then 4
  else if addr ≤ eventAddr 5 then 5
  else if addr ≤ eventAddr 6 then 6
  else 7

def eventData : List Byte := [3#8, 255#8, 0#8, 100#8, 1#8, 146#8, 1#8, 24#8, 2#8, 22#8, 3#8, 18#8, 4#8, 35#8]

def deltaAt (addr : Nat) : Word :=
  let p := cursor addr
  if p < 7 ∧ addr = eventAddr p then (eventData.getD (2 * p) 0#8).zeroExtend 64 else 0#64

theorem cursor_step (addr : Nat) :
    cursor (addr + 1) = cursor addr + if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 1 else 0 := by
  unfold cursor
  have step (k : Nat) (h : cursor addr = k) : True := trivial
  by_cases h0 : addr < 0xffe5ab
  · simp [eventAddr, show addr + 1 ≤ 0xffe5ab by omega, show addr ≤ 0xffe5ab by omega, show addr ≠ 0xffe5ab by omega]
  by_cases h0e : addr = 0xffe5ab; · subst h0e; decide
  by_cases h1 : addr < 0xffe6aa
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show addr + 1 ≤ 0xffe6aa by omega, show addr ≤ 0xffe6aa by omega, show addr ≠ 0xffe6aa by omega]
  by_cases h1e : addr = 0xffe6aa; · subst h1e; decide
  by_cases h2 : addr < 0xffe70e
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show addr + 1 ≤ 0xffe70e by omega, show addr ≤ 0xffe70e by omega, show addr ≠ 0xffe70e by omega]
  by_cases h2e : addr = 0xffe70e; · subst h2e; decide
  by_cases h3 : addr < 0xffe7a0
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show addr + 1 ≤ 0xffe7a0 by omega, show addr ≤ 0xffe7a0 by omega, show addr ≠ 0xffe7a0 by omega]
  by_cases h3e : addr = 0xffe7a0; · subst h3e; decide
  by_cases h4 : addr < 0xffe7b8
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show addr + 1 ≤ 0xffe7b8 by omega, show addr ≤ 0xffe7b8 by omega, show addr ≠ 0xffe7b8 by omega]
  by_cases h4e : addr = 0xffe7b8; · subst h4e; decide
  by_cases h5 : addr < 0xffe7ce
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show addr + 1 ≤ 0xffe7ce by omega, show addr ≤ 0xffe7ce by omega, show addr ≠ 0xffe7ce by omega]
  by_cases h5e : addr = 0xffe7ce; · subst h5e; decide
  by_cases h6 : addr < 0xffe7e0
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show ¬addr + 1 ≤ 0xffe7ce by omega, show ¬addr ≤ 0xffe7ce by omega, show addr + 1 ≤ 0xffe7e0 by omega, show addr ≤ 0xffe7e0 by omega, show addr ≠ 0xffe7e0 by omega]
  by_cases h6e : addr = 0xffe7e0; · subst h6e; decide
  simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show ¬addr + 1 ≤ 0xffe7ce by omega, show ¬addr ≤ 0xffe7ce by omega, show ¬addr + 1 ≤ 0xffe7e0 by omega, show ¬addr ≤ 0xffe7e0 by omega]

theorem cursor_event (addr : Nat) (hevent : addr = eventAddr (cursor addr)) (hsent : addr ≠ eventAddr 7) :
    cursor addr < 7 := by
  unfold cursor at *
  simp only [eventAddr] at *
  split_ifs at hevent ⊢ <;> simp_all

theorem cursor_bounds (addr : Nat) : cursor addr ≤ 7 := by
  unfold cursor
  split_ifs <;> decide

theorem event_gap (p : Fin 7) :
    eventAddr p + (eventData.getD (2 * p + 1) 0#8).toNat = eventAddr (p + 1) := by
  decide +kernel +revert

theorem event_addr_lt (p : Nat) : eventAddr p < MEMORY_BYTES := by
  cases p with
  | zero => decide
  | succ p =>
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [eventAddr, MEMORY_BYTES]


def EventState (src addr : Nat) (s : MachineState) : Prop :=
  s.getReg .x10 = BitVec.ofNat 64 (src + 2 * cursor addr) ∧
  s.getReg .x29 = BitVec.ofNat 64 (eventAddr (cursor addr))

def eventCycles (addr : Nat) : Nat :=
  if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 6 else 1

theorem cursor_mono : Monotone cursor := by
  intro a b hab
  have h1 : ∀ n, cursor n ≤ cursor (n + 1) := fun n => by rw [cursor_step]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (Nat.le_add_right a k)).trans (h1 (a + k))

theorem eventCycles_eq (addr : Nat) :
    eventCycles addr = 1 + 5 * (cursor (addr + 1) - cursor addr) := by
  rw [cursor_step]
  unfold eventCycles
  split_ifs <;> omega

theorem eventTransition {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (src addr : Nat)
    (hslo : VM_HI ≤ src) (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, PSteps img P s (eventCycles addr) (eventCycles addr) t ∧ t.pc = pc + 24#64 ∧
      EventState src (addr + 1) t ∧ t.getReg .x28 = s.getReg .x28 + deltaAt addr ∧
      RegsPreserved [.x7, .x10, .x28, .x29] s t ∧ ∀ w, t.getMem w = s.getMem w := by
  obtain ⟨h10, h29⟩ := he
  by_cases hit : addr = eventAddr (cursor addr)
  · have hi := cursor_event addr hit hSent
    have hh := And.intro hi hit
    have dst : s.getReg .x6 = s.getReg .x29 := h6.trans (hit ▸ h29.symm)
    have ptr : s.getReg .x10 + 1#64 = BitVec.ofNat 64 (src + (2 * cursor addr + 1)) := by
      rw [h10, ← BitVec.ofNat_add]
      congr 1
    have vd : accessValid (s.getReg .x10) 1 = true := by
      rw [h10]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      omega
    have vg : accessValid (s.getReg .x10 + 1#64) 1 = true := by
      rw [ptr]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      omega
    have hd := hsData (2 * cursor addr) (by omega)
    have hg := hsData (2 * cursor addr + 1) (by omega)
    have nxt : cursor (addr + 1) = cursor addr + 1 := by rw [cursor_step, if_pos hh]
    refine ⟨eventWrite s, by rw [eventCycles, if_pos hh]; exact applyEvent hcode hP s hpc dst vd vg (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega) (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega),
      by simp [eventWrite, hpc], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [eventWrite, h10, nxt]
      rw [← BitVec.ofNat_add]
      congr 1
    · simp [eventWrite, h6, ptr, hg, nxt]
      have widened (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_zext64, bv_ofNat_toNat_of_lt (by have := b.isLt; omega)]
      change BitVec.ofNat 64 addr + (eventData.getD (2 * cursor addr + 1) 0#8).zeroExtend 64 = _
      rw [widened, ← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      exact (congrArg (· + (eventData.getD (2 * cursor addr + 1) 0#8).toNat) hit).trans
        (event_gap ⟨cursor addr, hi⟩)
    · rw [deltaAt, if_pos hh]
      simp [eventWrite, h10, hd]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [eventWrite, getReg_setPC_simp, getReg_setReg_simp]
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    · intro w
      simp [eventWrite, MachineState.getMem_setReg, MachineState.getMem_setPC]
  · have hn : ¬ (cursor addr < 7 ∧ addr = eventAddr (cursor addr)) := fun h => hit h.2
    have dst : s.getReg .x6 ≠ s.getReg .x29 := by
      rw [h6, h29]
      apply ofNat_ne hit
      · unfold MEMORY_BYTES at ha
        omega
      · have hb := event_addr_lt (cursor addr)
        unfold MEMORY_BYTES at hb
        omega
    have nxt : cursor (addr + 1) = cursor addr := by rw [cursor_step, if_neg hn, Nat.add_zero]
    exact ⟨s.setPC (pc + 24#64), by simpa [eventCycles, hn] using skipEvent hcode hP s hpc dst,
      rfl, by simpa [EventState, nxt] using And.intro h10 h29, by simp [deltaAt, hn],
      setPC_regsPreserved _ _ _, fun _ => rfl⟩


end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

def bitCode : List (BitVec 32) :=
  [0x0012f393#32, 0x007e0e33#32] ++ eventCode ++
    [0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0xfd129ae3#32]

private def prepCode := bitCode.take 2
private def tailCode := bitCode.drop 9

shrincs_block bitPrep := symRun {} prepCode 0x1000#64 3
shrincs_block bitTail := symRun {} tailCode 0x1000#64 5

private theorem indepPrep : allPcIndep prepCode = true := rfl
private theorem indepTail : allPcIndep tailCode = true := rfl

theorem bitStep {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 12, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (src addr : Nat)
    (hslo : VM_HI ≤ src) (halo : VM_HI ≤ addr)
    (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, PSteps img P s (6 + eventCycles addr) (6 + eventCycles addr) t ∧
      t.pc = (if s.getReg .x5 >>> 1 = s.getReg .x17 then pc + 48#64 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (addr + 1) ∧
      t.getReg .x5 = s.getReg .x5 >>> 1 ∧
      t.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) + deltaAt addr ∧
      EventState src (addr + 1) t ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t ∧
      ∀ a, t.getMem a =
        (s.setByte (BitVec.ofNat 64 addr) ((t.getReg .x28).truncate 8)).getMem a := by
  have pcode : CodeAt img pc prepCode := by simpa [prepCode] using CodeAt.sub hcode 0 2 (by decide)
  have stP := symRun_psteps_reloc bitPrep indepPrep pcode (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [prepCode] at hi; omega)) s hpc trivial
  let u := bitPrep.res.st.toState s (bitPrep.res.pc.eval s + (pc - 0x1000#64))
  have pU : u.pc = pc + 8#64 := by
    change 4104#64 + (pc - 0x1000#64) = _
    simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)
  have rU : RegsPreserved [.x7, .x28] s u := SymState.regsPreserved (by decide) s _
  have mU : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) := rfl
  have ecode : CodeAt img (pc + 8#64) eventCode := CodeAt.sub hcode 2 6 (by decide)
  have heU : EventState src addr u := ⟨(rU _ (by decide)).trans he.1, (rU _ (by decide)).trans he.2⟩
  obtain ⟨v, stE, pV, heV, v28, rV, mV⟩ := eventTransition ecode (hP_sub (k := 2) (m := 6) hP (by decide)) u pU src addr hslo hs ha hSent
    ((rU _ (by decide)).trans h6) heU (fun i hi => (getByte_of_memEq mU _).trans (hsData _ hi))
  have hpcV : v.pc = pc + 32#64 := pV.trans (pc_add_const pc 8#64 24#64 32#64 rfl)
  have h6V : v.getReg .x6 = BitVec.ofNat 64 addr := (rV _ (by decide)).trans ((rU _ (by decide)).trans h6)
  have hv : accessValid (v.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply accessValid_1
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]
    exact ha
  have fS : fetch img v = some (.base (.SB .x6 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ rfl v hpcV]; rfl
  have stS := PSteps.of_sb (P := P) (by rw [hpcV]; exact hP 8 (by decide)) fS hv (by rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact safeRange_hi_1 (by unfold VM_HI at halo ⊢; omega) (by unfold MEMORY_BYTES at ha; omega))
  let w := (v.setByte (v.getReg .x6 + signExtend12 0#12) ((v.getReg .x28).truncate 8)).setPC (v.pc + 4#64)
  have pW : w.pc = pc + 36#64 := by
    change v.pc + 4#64 = _
    rw [hpcV, pc_add_const pc 32#64 4#64 36#64 rfl]
  have rW : RegsPreserved [] v w := fun _ _ => rfl
  have tcode : CodeAt img (pc + 36#64) tailCode := CodeAt.sub hcode 9 3 (by decide)
  have stT := symRun_psteps_reloc bitTail indepTail tcode (hP_sub (k := 9) (m := 3) hP (by decide)) w pW trivial
  let t := bitTail.res.st.toState w (bitTail.res.pc.eval w + (pc + 36#64 - 0x1000#64))
  have rT : RegsPreserved [.x5, .x6] w t := SymState.regsPreserved (by decide) w _
  have mT : ∀ a, t.getMem a = w.getMem a := fun _ => rfl
  have w5 : w.getReg .x5 = s.getReg .x5 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have w17 : w.getReg .x17 = s.getReg .x17 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have t28 : t.getReg .x28 = v.getReg .x28 := (rT _ (by decide)).trans (rW _ (by decide))
  have joined := (((stP.trans stE).trans stS).trans stT)
  have H : 2 + eventCycles addr + 1 + 3 = 6 + eventCycles addr := by omega
  refine ⟨t, PSteps.of_eq joined H H, ?_, ?_, ?_, (t28.trans v28).trans (by rw [u28]), ?_, ?_, ?_⟩
  · have raw : t.pc =
        (if ((w.getReg .x5 >>> 1) != w.getReg .x17) = true then 4060#64 else 4108#64) +
          (pc + 36#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, bitTail.res, E.eval, BinOp.eval, CmpOp.eval]
    rw [raw, w5, w17]
    by_cases h : s.getReg .x5 >>> 1 = s.getReg .x17
    · simp [h, pc_reloc pc 4108#64 36#64 48#64 (by decide)]
    · simp [h, pc_reloc pc 4060#64 36#64 0#64 (by decide)]
  · have tv : t.getReg .x6 = w.getReg .x6 + 1#64 := rfl
    rw [tv, (rW .x6 (by decide)).trans h6V, ← BitVec.ofNat_add]
  · have tv : t.getReg .x5 = w.getReg .x5 >>> 1 := rfl
    rw [tv, w5]
  · exact ⟨((rT _ (by decide)).trans (rW _ (by decide))).trans heV.1,
      ((rT _ (by decide)).trans (rW _ (by decide))).trans heV.2⟩
  · let c : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
    change RegsPreserved c s t
    have rUV : RegsPreserved c s v := rU.trans rV (by decide) (by decide)
    have rUW : RegsPreserved c s w := rUV.trans rW (fun _ h => h) (by decide)
    exact rUW.trans rT (fun _ h => h) (by decide)
  · intro a
    rw [mT]
    simp only [w, MachineState.getMem_setPC, h6V, show signExtend12 0#12 = 0#64 from rfl,
      BitVec.add_zero, t28]
    unfold MachineState.setByte
    dsimp only
    by_cases h : a = alignToDword (BitVec.ofNat 64 addr)
    · rw [h, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, mV, mU]
    · rw [MachineState.getMem_setMem_ne h, MachineState.getMem_setMem_ne h, mV, mU]

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

private abbrev clobBit : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

def maskShift (mask : Byte) (i : Nat) : Word :=
  BitVec.ofNat 64 (mask.toNat + 256) >>> i

private theorem marker_check :
    ∀ b : Fin 256, ∀ i : Fin 9,
      (BitVec.ofNat 64 (b.val + 256) >>> i.val) = 1#64 ↔ i.val = 8 := by
  decide +kernel

theorem maskShift_marker (mask : Byte) (i : Nat) (hi : i ≤ 8) :
    maskShift mask i = 1#64 ↔ i = 8 :=
  marker_check ⟨mask.toNat, mask.isLt⟩ ⟨i, by omega⟩

def byteAccum (mask : Byte) (base : Nat) (start : Word) : Nat → Word
  | 0 => start
  | i + 1 => byteAccum mask base start i + (maskShift mask i &&& 1#64) + deltaAt (base + i)

def byteCycles (base i n : Nat) : Nat :=
  7 * n + 5 * (cursor (base + i + n) - cursor (base + i))

theorem byteLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 12, P (pc + BitVec.ofNat 64 (4 * i)))
    (src base : Nat) (mask : Byte) (start : Word) (hslo : VM_HI ≤ src) (hblo : VM_HI ≤ base) (hs : src + 14 ≤ MEMORY_BYTES)
    (hb : base + 8 ≤ src) (hal : base % 8 = 0)
    (hSent : eventAddr 7 < base ∨ base + 8 ≤ eventAddr 7) :
    ∀ (n i : Nat) (s : MachineState), 0 < n → i + n = 8 → s.pc = pc →
    s.getReg .x6 = BitVec.ofNat 64 (base + i) → s.getReg .x5 = maskShift mask i →
    s.getReg .x17 = 1#64 → s.getReg .x28 = byteAccum mask base start i →
    EventState src (base + i) s →
    (∀ j < 14, s.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8) →
    (∀ j < i, s.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum mask base start (j + 1)).truncate 8) →
    ∃ t, PSteps img P s (byteCycles base i n) (byteCycles base i n) t ∧ t.pc = pc + 48#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8) ∧ t.getReg .x28 = byteAccum mask base start 8 ∧
      EventState src (base + 8) t ∧ RegsPreserved clobBit s t ∧
      (∀ j < 8, t.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum mask base start (j + 1)).truncate 8) ∧
      (∀ a, a.toNat < base ∨ base + 8 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro i s hn hi hp h6 h5 h17 h28 he hd hout
    have ha : base + i < MEMORY_BYTES := by omega
    have sent : base + i ≠ eventAddr 7 := by rcases hSent with h | h <;> omega
    obtain ⟨u, st, up, u6, u5, u28, eu, ru, mu⟩ := bitStep hcode hP s hp src (base + i) hslo (by omega) hs ha sent h6 he hd
    have a1 : base + i + 1 = base + (i + 1) := by omega
    rw [a1] at u6 eu
    have shift : maskShift mask i >>> 1 = maskShift mask (i + 1) := by
      unfold maskShift
      rw [BitVec.shiftRight_add]
    rw [h5, shift, h17] at up
    rw [h5, shift] at u5
    rw [h28, h5] at u28
    change u.getReg .x28 = byteAccum mask base start (i + 1) at u28
    have uOut j (hj : j < i + 1) : u.getByte (BitVec.ofNat 64 (base + j)) =
        (byteAccum mask base start (j + 1)).truncate 8 := by
      rw [getByte_of_memEq mu]
      by_cases h : j = i
      · subst j
        rw [getByte_setByte_eq, u28]
      · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by unfold MEMORY_BYTES at ha; omega)
          (by unfold MEMORY_BYTES at ha; omega))]
        exact hout j (by omega)
    have uMem (a : Word) (hm : a.toNat < base ∨ base + 8 ≤ a.toNat) :
        u.getMem a = s.getMem a := by
      rw [mu]
      apply mem_outside_setByte hal (by omega) _ a hm
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]
      omega
    have uData j (hj : j < 14) : u.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8 := by
      rw [← hd j hj]
      unfold MachineState.getByte
      rw [uMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      omega
    have costSplit : 6 + eventCycles (base + i) + byteCycles base (i + 1) n =
        byteCycles base i (n + 1) := by
      rw [eventCycles_eq, a1]
      unfold byteCycles
      have l := cursor_mono (show base + i ≤ base + (i + 1) by omega)
      have r := cursor_mono (show base + (i + 1) ≤ base + (i + 1) + n by omega)
      rw [show base + i + (n + 1) = base + (i + 1) + n by omega]
      omega
    cases n with
    | zero =>
      have hi8 : i + 1 = 8 := by omega
      have hh := (maskShift_marker mask (i + 1) (by omega)).2 hi8
      rw [if_pos hh] at up
      rw [hi8] at u6 eu u28 uOut
      refine ⟨u, PSteps.of_eq st ?_ ?_, up, u6, u28, eu, ru, uOut, uMem⟩ <;>
        simpa [byteCycles] using costSplit
    | succ n =>
      have hh : maskShift mask (i + 1) ≠ 1#64 := fun h =>
        (by omega : i + 1 ≠ 8) ((maskShift_marker mask (i + 1) (by omega)).1 h)
      rw [if_neg hh] at up
      obtain ⟨t, stT, tp, t6, t28, te, tr, tout, tm⟩ := ih (i + 1) u (by omega) (by omega)
        up u6 u5 ((ru _ (by decide)).trans h17) u28 eu uData uOut
      exact ⟨t, PSteps.of_eq (st.trans stT) costSplit costSplit, tp, t6, t28, te,
        ru.trans tr (fun _ h => h) (fun _ h => h), tout, fun a ha => (tm a ha).trans (uMem a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

private abbrev clobTable : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29]

def tableCode : List (BitVec 32) :=
  [0x00014283#32, 0x00110113#32, 0x1002e293#32] ++ bitCode ++ [0xfde312e3#32]

private def readMaskTail := (tableCode.drop 1).take 2
private def tableBranch := tableCode.drop 15

shrincs_block readMask := symRun {} readMaskTail 0x1000#64 3
shrincs_block repeatTable := symRun {} tableBranch 0x1000#64 2

def tableAccum (masks : Nat → Byte) (base : Nat) : Nat → Word
  | 0 => 0#64
  | j + 1 => byteAccum (masks j) (base + 8 * j) (tableAccum masks base j) 8

def tableCell (masks : Nat → Byte) (base j i : Nat) : Byte :=
  (byteAccum (masks j) (base + 8 * j) (tableAccum masks base j) (i + 1)).truncate 8

def tableCycles (base j n : Nat) :=
  60 * n + 5 * (cursor (base + 256) - cursor (base + 8 * j))

private theorem shift0 (b : Byte) : b.zeroExtend 64 ||| 256#64 = maskShift b 0 := by
  revert b
  have check : ∀ i : Fin 256, (BitVec.ofNat 64 i.val ||| 256#64) = maskShift (BitVec.ofNat 8 i.val) 0 := by
    decide +kernel
  intro b
  have h := check ⟨b.toNat, b.isLt⟩
  have w : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_zext64, bv_ofNat_toNat_of_lt (by have := b.isLt; omega)]
  rw [w]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem tableLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableCode)
    (hP : ∀ i < 16, P (pc + BitVec.ofNat 64 (4 * i)))
    (src masksBase base : Nat) (masks : Nat → Byte)
    (hblo : VM_HI ≤ base)
    (hs : src + 14 ≤ MEMORY_BYTES) (hm : masksBase + 32 ≤ MEMORY_BYTES)
    (hSrc : base + 256 ≤ src) (hMasks : base + 256 ≤ masksBase)
    (hal : base % 8 = 0) (hSent : eventAddr 7 < base ∨ base + 256 ≤ eventAddr 7) :
    ∀ n j (s : MachineState), 0 < n → j + n = 32 →
    s.pc = pc → s.getReg .x2 = BitVec.ofNat 64 (masksBase + j) →
    s.getReg .x6 = BitVec.ofNat 64 (base + 8 * j) → s.getReg .x17 = 1#64 →
    s.getReg .x28 = tableAccum masks base j → s.getReg .x30 = BitVec.ofNat 64 (base + 256) →
    EventState src (base + 8 * j) s →
    (∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) →
    (∀ i < 32, s.getByte (BitVec.ofNat 64 (masksBase + i)) = masks i) →
    (∀ k < j, ∀ i < 8, s.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i) →
    ∃ t, PSteps img P s (tableCycles base j n) (tableCycles base j n) t ∧ t.pc = pc + 64#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (masksBase + 32) ∧ t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      EventState src (base + 256) t ∧ RegsPreserved clobTable s t ∧
      (∀ k < 32, ∀ i < 8, t.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i) ∧
      (∀ a, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro j s hn hj hpc h2 h6 h17 h28 h30 he hd hdata hout
    have fL : fetch img s = some (.base (.LBU .x5 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
    have hs2 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (masksBase + j) := by
      rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have vL : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
      rw [hs2]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
      omega
    let a := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have stL : PSteps img P s 1 1 a := PSteps.of_lbu (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) fL vL (by rw [hs2]; exact safeRange_hi_1 (by omega) (by unfold MEMORY_BYTES at hm; omega))
    have ap : a.pc = pc + 4#64 := by simp [a, hpc]
    have a5 : a.getReg .x5 = (masks j).zeroExtend 64 := by simp [a, hs2, hdata j (by omega)]
    have ar : RegsPreserved [.x5] s a := fun r hr => by
      simp only [a, getReg_setPC_simp, getReg_setReg_simp, List.mem_singleton] at hr ⊢
      simp [hr]
    have am : ∀ w, a.getMem w = s.getMem w := fun _ => rfl
    have pcode : CodeAt img (pc + 4#64) readMaskTail := CodeAt.sub hcode 1 2 (by decide)
    have stP := symRun_psteps_reloc readMask (by decide) pcode (hP_sub (k := 1) (m := 2) hP (by decide)) a ap trivial
    let b := readMask.res.st.toState a (readMask.res.pc.eval a + (pc + 4#64 - 0x1000#64))
    have bp : b.pc = pc + 12#64 := by
      exact pc_reloc pc 4104#64 4#64 12#64 (by decide)
    have b5 : b.getReg .x5 = maskShift (masks j) 0 := by
      change a.getReg .x5 ||| 256#64 = _
      rw [a5, shift0]
    have b2 : b.getReg .x2 = BitVec.ofNat 64 (masksBase + (j + 1)) := by
      change a.getReg .x2 + 1#64 = _
      rw [(ar _ (by decide)).trans h2, ← BitVec.ofNat_add]
      congr 1
    have br0 : RegsPreserved [.x2, .x5] a b := SymState.regsPreserved (by decide) a _
    have br : RegsPreserved [.x2, .x5] s b := ar.trans br0 (by decide) (by decide)
    have bm : ∀ w, b.getMem w = s.getMem w := fun _ => rfl
    have bcode : CodeAt img (pc + 12#64) bitCode := CodeAt.sub hcode 3 12 (by decide)
    let off := base + 8 * j
    have hbSent : eventAddr 7 < off ∨ off + 8 ≤ eventAddr 7 := by
      dsimp [off]
      rcases hSent with h | h <;> omega
    have bE : EventState src off b := ⟨(br _ (by decide)).trans he.1, (br _ (by decide)).trans he.2⟩
    obtain ⟨v, stB, vp, v6, v28, ve, vr, vout, vm⟩ := byteLoop bcode (hP_sub (k := 3) (m := 12) hP (by decide)) src off (masks j)
      (tableAccum masks base j) (by omega) (by dsimp [off]; omega) hs (by dsimp [off]; omega) (by dsimp [off]; omega) hbSent 8 0 b
      (by decide) (by decide) bp (by simpa using (br _ (by decide)).trans h6) b5
      ((br _ (by decide)).trans h17) ((br _ (by decide)).trans h28)
      (by simpa using bE) (fun i hi => (getByte_of_memEq bm _).trans (hd i hi)) (by simp)
    have vNext : off + 8 = base + 8 * (j + 1) := by dsimp [off]; omega
    rw [vNext] at v6 ve
    have vp' : v.pc = pc + 60#64 := vp.trans (pc_add_const pc 12#64 48#64 60#64 rfl)
    have tcode : CodeAt img (pc + 60#64) tableBranch := CodeAt.sub hcode 15 1 (by decide)
    have stT := symRun_psteps_reloc repeatTable (by decide) tcode (hP_sub (k := 15) (m := 1) hP (by decide)) v vp' trivial
    let t := repeatTable.res.st.toState v (repeatTable.res.pc.eval v + (pc + 60#64 - 0x1000#64))
    have tr0 : RegsPreserved [] v t := SymState.regsPreserved (by decide) v _
    have trB : RegsPreserved clobTable s v := br.trans vr (by decide) (by decide)
    have tr : RegsPreserved clobTable s t := trB.trans tr0 (fun _ h => h) (by decide)
    have tm0 : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
    have tm : ∀ a, a.toNat < off ∨ off + 8 ≤ a.toNat → t.getMem a = s.getMem a :=
      fun w hw => (tm0 w).trans ((vm w hw).trans (bm w))
    have t6 : t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (j + 1)) := (tr0 _ (by simp)).trans v6
    have v30 : v.getReg .x30 = BitVec.ofNat 64 (base + 256) := (trB _ (by decide)).trans h30
    have tp_raw : t.pc =
        (if ((BitVec.ofNat 64 (base + 8 * (j + 1))) != BitVec.ofNat 64 (base + 256)) = true then 4036#64 else 4100#64) +
          (pc + 60#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, repeatTable.res, E.eval, CmpOp.eval, v6, v30]
    have t2 : t.getReg .x2 = BitVec.ofNat 64 (masksBase + (j + 1)) :=
      (tr0 _ (by simp)).trans ((vr _ (by decide)).trans b2)
    have t28 : t.getReg .x28 = tableAccum masks base (j + 1) := (tr0 _ (by simp)).trans v28
    have tE : EventState src (base + 8 * (j + 1)) t := ⟨(tr0 _ (by simp)).trans ve.1, (tr0 _ (by simp)).trans ve.2⟩
    have tOut k (hk : k < j + 1) i (hi : i < 8) :
        t.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i := by
      by_cases h : k = j
      · subst k
        exact (getByte_of_memEq tm0 _).trans (vout i hi)
      · rw [← hout k (by omega) i hi]
        unfold MachineState.getByte
        rw [tm]
        left
        dsimp [off]
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
        omega
    have srcUnder (m a : Nat) (hm : base + 256 ≤ m) (hA : m + a < MEMORY_BYTES) :
        t.getByte (BitVec.ofNat 64 (m + a)) = s.getByte (BitVec.ofNat 64 (m + a)) := by
      unfold MachineState.getByte
      rw [tm]
      right
      dsimp [off]
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hA; omega)]
      omega
    have subFrame (w : Word) (hw : w.toNat < base ∨ base + 256 ≤ w.toNat) :
        t.getMem w = s.getMem w := tm w (by dsimp [off]; omega)
    have stAll : PSteps img P s (1 + 2 + byteCycles off 0 8 + 1) (1 + 2 + byteCycles off 0 8 + 1) t :=
      ((stL.trans stP).trans stB).trans stT
    have costSplit : 1 + 2 + byteCycles off 0 8 + 1 + tableCycles base (j + 1) n =
        tableCycles base j (n + 1) := by
      unfold tableCycles byteCycles
      simp only [Nat.add_zero, vNext]
      dsimp [off]
      have h := cursor_mono (show base + 8 * j ≤ base + 8 * (j + 1) by omega)
      have h' := cursor_mono (show base + 8 * (j + 1) ≤ base + 256 by omega)
      omega
    cases n with
    | zero =>
      have heq : j + 1 = 32 := by omega
      rw [heq] at t2 t6 tE tOut tp_raw
      have tp : t.pc = pc + 64#64 := by
        simpa [pc_reloc pc 4100#64 60#64 64#64 (by decide)] using tp_raw
      have cost0 : tableCycles base (j + 1) 0 = 0 := by rw [heq]; simp [tableCycles]
      rw [cost0, Nat.add_zero] at costSplit
      exact ⟨t, PSteps.of_eq stAll costSplit costSplit, tp, t2, t6, tE, tr, tOut, subFrame⟩
    | succ n =>
      have hne : BitVec.ofNat 64 (base + 8 * (j + 1)) ≠ BitVec.ofNat 64 (base + 256) :=
        ofNat_ne (by omega) (by unfold MEMORY_BYTES at hm; omega) (by unfold MEMORY_BYTES at hm; omega)
      have tp : t.pc = pc := by
        simpa [hne, pc_reloc pc 4036#64 60#64 0#64 (by decide)] using tp_raw
      obtain ⟨u, stU, up, u2, u6, ue, ur, uout, um⟩ := ih (j + 1) t (by omega) (by omega)
        tp t2 t6 ((tr _ (by decide)).trans h17) t28 ((tr _ (by decide)).trans h30) tE
        (fun i hi => (srcUnder src i hSrc (by omega)).trans (hd i hi))
        (fun i hi => (srcUnder masksBase i hMasks (by omega)).trans (hdata i hi)) tOut
      exact ⟨u, PSteps.of_eq (stAll.trans stU) costSplit costSplit, up, u2, u6, ue,
        tr.trans ur (fun _ h => h) (fun _ h => h), uout, fun a ha => (um a ha).trans (subFrame a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

def tableEntryCode : List (BitVec 32) := [0x011f9463#32, 0x97020313#32]
def tableSetupCode : List (BitVec 32) := [0x00000e13#32, 0x10030f13#32]
def tableEndCode : List (BitVec 32) := [0xffff8f93#32, 0xfa0f96e3#32]

private def tableSelect := tableEntryCode.take 1
private def setMtBase := tableEntryCode.drop 1
shrincs_block selectTable := symRun {} tableSelect 0x1000#64 2
shrincs_block loadMtBase := symRun {} setMtBase 0x1000#64 2
shrincs_block tableSetup := symRun {} tableSetupCode 0x1000#64 3
shrincs_block countTable := symRun {} tableEndCode 0x1000#64 3

def entryCycles (k : Nat) : Nat := if k = 1 then 2 else 1

theorem enterTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEntryCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h17 : s.getReg .x17 = 1#64)
    (h4 : s.getReg .x4 = 0x1000000#64) :
    ∃ t, PSteps img P s (entryCycles k) (entryCycles k) t ∧ t.pc = pc + 8#64 ∧
      t.getReg .x6 = (if k = 1 then 0xfff970#64 else s.getReg .x6) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have selectCode : CodeAt img pc tableSelect := by
    simpa [tableSelect] using CodeAt.sub hcode 0 1 (by decide)
  have st := symRun_psteps_reloc selectTable (by decide) selectCode (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [tableSelect] at hi; omega)) s hpc trivial
  let u := selectTable.res.st.toState s (selectTable.res.pc.eval s + (pc - 0x1000#64))
  have ur : RegsPreserved [] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hcond : (s.getReg .x31 != s.getReg .x17) = decide (k ≠ 1) := by
    rw [h31, h17]
    rcases kin with rfl | rfl | rfl | rfl <;> decide
  have up : u.pc = if k = 1 then pc + 4#64 else pc + 8#64 := by
    have raw : u.pc = (if (s.getReg .x31 != s.getReg .x17) = true then 4104#64 else 4100#64)
        + (pc - 0x1000#64) := rfl
    rw [raw, hcond]
    by_cases h : k = 1
    · simp [h]; bv_omega
    · simp [h]; bv_omega
  by_cases h : k = 1
  · rw [if_pos h] at up
    have loadCode : CodeAt img (pc + 4#64) setMtBase := CodeAt.sub hcode 1 1 (by decide)
    have stM := symRun_psteps_reloc loadMtBase (by decide) loadCode (hP_sub (k := 1) (m := 1) hP (by decide)) u up trivial
    let t := loadMtBase.res.st.toState u (loadMtBase.res.pc.eval u + (pc + 4#64 - 0x1000#64))
    have tr : RegsPreserved [.x6] u t := SymState.regsPreserved (by decide) u _
    have tc : entryCycles k = 2 := if_pos h
    refine ⟨t, PSteps.of_eq (st.trans stM) tc.symm tc.symm, ?_, ?_,
      ur.trans tr (by decide) (by decide), fun a => um a⟩
    · change 4100#64 + (pc + 4#64 - 0x1000#64) = _
      bv_omega
    · rw [if_pos h]
      change u.getReg .x4 + 0xfffffffffffff970#64 = _
      rw [ur _ (by decide), h4]
      decide
  · rw [if_neg h] at up ⊢
    have tc : entryCycles k = 1 := if_neg h
    exact ⟨u, PSteps.of_eq st tc.symm tc.symm, up, ur _ (by decide), ur.mono (by decide), um⟩

theorem setupTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableSetupCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, PSteps img P s 2 2 t ∧ t.pc = pc + 8#64 ∧ t.getReg .x28 = 0#64 ∧
      t.getReg .x30 = s.getReg .x6 + 256#64 ∧ RegsPreserved [.x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_psteps_reloc tableSetup (by decide) hcode hP s hpc trivial
  let t := tableSetup.res.st.toState s (tableSetup.res.pc.eval s + (pc - 0x1000#64))
  refine ⟨t, st, ?_, rfl, rfl, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  change 4104#64 + (pc - 0x1000#64) = _
  simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)

theorem finishTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEndCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, PSteps img P s 2 2 t ∧ t.pc = (if k = 1 then pc + 8#64 else pc - 80#64) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ RegsPreserved [.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_psteps_reloc countTable (by decide) hcode hP s hpc trivial
  let t := countTable.res.st.toState s (countTable.res.pc.eval s + (pc - 0x1000#64))
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have u31 : s.getReg .x31 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
    rw [h31]
    rcases kin with rfl | rfl | rfl | rfl <;> decide
  refine ⟨t, st, ?_, u31, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  have raw : t.pc =
      (if (s.getReg .x31 + 0xffffffffffffffff#64 != 0#64) = true then 4016#64 else 4104#64)
        + (pc - 0x1000#64) := rfl
  rw [raw, u31]
  have yes : 4104#64 + (pc - 0x1000#64) = pc + 8#64 := by
    simpa only [BitVec.add_zero] using pc_reloc pc 4104#64 0#64 8#64 (by decide)
  have no : 4016#64 + (pc - 0x1000#64) = pc - 80#64 := by
    bv_omega
  rcases kin with rfl | rfl | rfl | rfl <;> first | exact yes | exact no

end ShrincsGolfCandidate.S2769.Machine.R14Event



/-! Shared native table expansion and boot handoffs. -/

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.R14Event ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def initWords : List (BitVec 32) := [0x01000237#32, 0x00ffe1b7#32, 0x4f018313#32, 0x00400f93#32, 0x00100893#32]
private def eventInitCode : List (BitVec 32) := [0x0bb30e93#32, 0x08010513#32]
def bodyWords : List (BitVec 32) := eventInitCode ++ tableEntryCode ++ tableSetupCode ++ tableCode ++ tableEndCode
def words : List (BitVec 32) := initWords ++ bodyWords

shrincs_block symInit := symRun {} initWords 0x1000#64 6
shrincs_block initEvents := symRun {} eventInitCode 0x1000#64 4

private theorem indInit : allPcIndep initWords = true := rfl
private theorem presInit : regFilePreserved [.x3, .x6, .x4, .x17, .x31] symInit.res.st.regs = true := rfl
private abbrev clobAll : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]

private abbrev PackedAt (s : MachineState) (src : Nat) : Prop :=
  ∀ i < 142, s.getByte (BitVec.ofNat 64 (src + i)) = mtPacked.getD i 0#8

private abbrev TableAt (s : MachineState) (base : Nat) (bs : List Byte) : Prop :=
  ∀ k < 32, s.getMem (BitVec.ofNat 64 (base + 8 * k)) = bytesToWordLE ((bs.drop (8 * k)).take 8)

private def MatchesTable (base off : Nat) (bs : List Byte) : Prop :=
  ∀ k : Fin 32, ∀ b : Fin 8, tableCell (fun i => mtPacked.getD (off + i) 0#8) base k b =
    extractByte (bytesToWordLE ((bs.drop (8 * k.val)).take 8)) b

private theorem packedEvents :
    ∀ i : Fin 14, mtPacked.getD (128 + i.val) 0#8 = eventData.getD i 0#8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tableConstants :
    MatchesTable 0xffe4f0 0 r0Bytes ∧ MatchesTable 0xffe5f0 32 r1Bytes ∧
    MatchesTable 0xffe6f0 64 r14Bytes ∧ MatchesTable 0xfff970 96 mtBytes := by
  unfold MatchesTable
  decide +kernel

private def nextBase (base k : Nat) : Nat := if k = 2 then 0xfff970 else base + 256
private def oneCycles (base k : Nat) : Nat := entryCycles k + 2 + tableCycles base 0 32 + 2

private theorem keepPacked {s t : MachineState} {src base : Nat} (hs : src + 142 ≤ MEMORY_BYTES)
    (hbase : base + 256 ≤ src) (hal : base % 8 = 0)
    (hm : ∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : PackedAt s src) : PackedAt t src := by
  intro i hi
  rw [← hd i hi]
  unfold MachineState.getByte
  rw [hm]
  right
  have ha := bv_ofNat_toNat_of_lt (n := src + i) (by unfold MEMORY_BYTES at hs; omega)
  rw [alignToDword_toNat, ha]
  omega

private theorem keepTable {s t : MachineState} {base fresh : Nat} {bs : List Byte}
    (hb : base + 256 ≤ MEMORY_BYTES)
    (disjoint : base + 256 ≤ fresh ∨ fresh + 256 ≤ base)
    (hm : ∀ a : Word, a.toNat < fresh ∨ fresh + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : TableAt s base bs) : TableAt t base bs := by
  intro j hj
  rw [hm, hd j hj]
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]
  omega

private theorem runOne {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 24, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R + 8#64) (src base off k : Nat) (bs : List Byte)
    (hblo : VM_HI ≤ base) (hs : src + 142 ≤ MEMORY_BYTES) (hoff : off + 32 ≤ 142) (hbase : base + 256 ≤ src)
    (hal : base % 8 = 0) (hsent : eventAddr 7 < base ∨ base + 256 ≤ eventAddr 7)
    (hk : 1 ≤ k ∧ k ≤ 4) (hnext : cursor (base + 256) = cursor (nextBase base k))
    (hconstants : MatchesTable base off bs) (hmt : k = 1 → base = 0xfff970)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (src + off)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (if k = 1 then 0xffe7f0 else base))
    (h17 : s.getReg .x17 = 1#64) (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h4 : s.getReg .x4 = 0x1000000#64)
    (he : EventState (src + 128) base s) (hd : PackedAt s src) :
    ∃ t, PSteps img P s (oneCycles base k) (oneCycles base k) t ∧
      t.pc = (if k = 1 then R + 96#64 else R + 8#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + (off + 32)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ EventState (src + 128) (nextBase base k) t ∧
      TableAt t base bs ∧
      (∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved clobAll s t := by
  have entry : CodeAt img (R + 8#64) tableEntryCode := CodeAt.sub hcode 2 2 (by decide)
  have init : CodeAt img (R + 16#64) tableSetupCode := CodeAt.sub hcode 4 2 (by decide)
  have loop : CodeAt img (R + 24#64) tableCode := CodeAt.sub hcode 6 16 (by decide)
  have tail : CodeAt img (R + 88#64) tableEndCode := CodeAt.sub hcode 22 2 (by decide)
  obtain ⟨p, stP, pp, p6, pr, pm⟩ := enterTable entry (hP_sub (k := 2) (m := 2) hP (by decide)) s hpc k hk h31 h17 h4
  have pPC := pp.trans (pc_add_const R 8#64 8#64 16#64 rfl)
  have pBase : p.getReg .x6 = BitVec.ofNat 64 base := by
    by_cases h : k = 1
    · rw [p6, if_pos h, hmt h]
    · rw [p6, if_neg h, h6, if_neg h]
  obtain ⟨u, stU, up, u28, u30, rU, mU⟩ := setupTable init (hP_sub (k := 4) (m := 2) hP (by decide)) p pPC
  have ur := pr.trans rU (c := [.x6, .x28, .x30]) (by decide) (by decide)
  have um : ∀ a, u.getMem a = s.getMem a := fun a => (mU a).trans (pm a)
  have uPC := up.trans (pc_add_const R 16#64 8#64 24#64 rfl)
  let masks := fun i : Nat => mtPacked.getD (off + i) 0#8
  have uE : EventState (src + 128) base u := ⟨(ur _ (by decide)).trans he.1, (ur _ (by decide)).trans he.2⟩
  have uEnd : u.getReg .x30 = BitVec.ofNat 64 (base + 256) := by
    rw [u30, pBase, ← BitVec.ofNat_add]
  obtain ⟨v, stV, vp, v2, v6, ve, vr, vCells, vm⟩ :=
    tableLoop loop (hP_sub (k := 6) (m := 16) hP (by decide)) (src + 128) (src + off) base masks hblo (by omega) (by omega) (by omega) (by omega)
      hal hsent 32 0 u (by decide) (by decide) uPC
      (by simpa using (ur _ (by decide)).trans h2) (by simpa using (rU _ (by decide)).trans pBase)
      ((ur _ (by decide)).trans h17) u28 uEnd (by simpa using uE)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)]; exact packedEvents ⟨i, hi⟩)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)])
      (by simp)
  have vPC := vp.trans (pc_add_const R 24#64 64#64 88#64 rfl)
  have bR : RegsPreserved clobAll s v := ur.trans vr (by decide) (by decide)
  obtain ⟨t, stT, tp, t31, tr, tm⟩ := finishTable tail (hP_sub (k := 22) (m := 2) hP (by decide)) v vPC k hk
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans h31))
  have hcycle : entryCycles k + 2 + tableCycles base 0 32 + 2 = oneCycles base k := rfl
  refine ⟨t, PSteps.of_eq (((stP.trans stU).trans stV).trans stT) hcycle hcycle, ?_, ?_, ?_, t31, ?_, ?_, ?_,
    bR.trans tr (fun _ h => h) (by decide)⟩
  · rw [tp]
    split_ifs
    · exact pc_add_const R 88#64 8#64 96#64 rfl
    · rw [BitVec.sub_eq_add_neg]
      exact pc_add_const R 88#64 (-80#64) 8#64 rfl
  · rw [tr _ (by decide), v2, Nat.add_assoc]
  · rw [tr _ (by decide), v6]
  · rw [EventState, ← hnext]
    exact ⟨(tr _ (by decide)).trans ve.1, (tr _ (by decide)).trans ve.2⟩
  · intro j hj
    have hh : base + 8 * j + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at hs; omega
    refine wordOfBytes t (base + 8 * j) (by omega) hh _ fun b hb => ?_
    rw [getByte_of_memEq tm, vCells _ hj _ hb]
    exact hconstants ⟨j, hj⟩ ⟨b, hb⟩
  · intro a ha
    exact (tm a).trans ((vm a ha).trans (um a))

theorem run_body_psteps {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 24, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, PSteps img P s 7738 7738 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = 0xffe803#64 ∧
      TableAt t 0xffe4f0 r0Bytes ∧ TableAt t 0xffe5f0 r1Bytes ∧
      TableAt t 0xffe6f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  have ic : CodeAt img R eventInitCode := by
    have hc : CodeAt img (R + 0#64) eventInitCode := CodeAt.sub hcode 0 2 (by decide)
    simpa only [BitVec.add_zero] using hc
  have st := symRun_psteps_reloc initEvents (by decide) ic (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [eventInitCode] at hi; omega)) s hpc trivial
  let u := initEvents.res.st.toState s (initEvents.res.pc.eval s + (R - 0x1000#64))
  have up : u.pc = R + 8#64 := by
    change 4104#64 + (R - 0x1000#64) = _
    simpa using pc_reloc R 4104#64 0#64 8#64 (by decide)
  have ur : RegsPreserved [.x10, .x29] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (srcBase + 0) := by
    rw [ur _ (by decide), hx2, Nat.add_zero]
  have ue : EventState (srcBase + 128) 0xffe4f0 u := by
    refine ⟨?_, ?_⟩
    · change s.getReg .x2 + 128#64 = BitVec.ofNat 64 (srcBase + 128)
      rw [hx2, ← BitVec.ofNat_add]
    · change s.getReg .x6 + 187#64 = _
      rw [hx6]
      decide
  obtain ⟨q0, st0, p0, q02, q06, q031, e0, h0, m0, r0⟩ :=
    runOne hcode hP u up srcBase 0xffe4f0 0 4 r0Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.1 (by decide)
      u2 ((ur _ (by decide)).trans hx6) ((ur _ (by decide)).trans hx17) ((ur _ (by decide)).trans hx31)
      ((ur _ (by decide)).trans hx4) ue (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  have rq0 : RegsPreserved clobAll s q0 := ur.trans r0 (by decide) (fun _ h => h)
  have dq0 := keepPacked hsb_hi (by omega) (by decide) m0 (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  obtain ⟨q1, st1, p1, q12, q16, q131, e1, h1, m1, r1⟩ :=
    runOne hcode hP q0 p0 srcBase 0xffe5f0 32 3 r1Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.1 (by decide)
      q02 q06 ((rq0 _ (by decide)).trans hx17) q031 ((rq0 _ (by decide)).trans hx4) e0 dq0
  have rq1 := rq0.trans r1 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq1 := keepPacked hsb_hi (by omega) (by decide) m1 dq0
  obtain ⟨q14, st14, p14, q142, q146, q1431, e14, h14, m14, r14⟩ :=
    runOne hcode hP q1 p1 srcBase 0xffe6f0 64 2 r14Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.1 (by decide)
      q12 q16 ((rq1 _ (by decide)).trans hx17) q131 ((rq1 _ (by decide)).trans hx4) e1 dq1
  have rq14 := rq1.trans r14 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq14 := keepPacked hsb_hi (by omega) (by decide) m14 dq1
  obtain ⟨t, stMt, pMt, _, t6, _, eMt, hMt, mMt, rMt⟩ :=
    runOne hcode hP q14 p14 srcBase 0xfff970 96 1 mtBytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.2 (by decide)
      q142 q146 ((rq14 _ (by decide)).trans hx17) q1431 ((rq14 _ (by decide)).trans hx4) e14 dq14
  have tr := rq14.trans rMt (c := clobAll) (fun _ h => h) (fun _ h => h)
  have cost : 2 + oneCycles 0xffe4f0 4 + oneCycles 0xffe5f0 3 + oneCycles 0xffe6f0 2 + oneCycles 0xfff970 1 = 7738 := by decide +kernel
  have hcursor : 128 + 2 * cursor (nextBase 0xfff970 1) = 142 := by decide +kernel
  have tSrc : t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) := by
    have he := eMt.1
    change t.getReg .x10 = BitVec.ofNat 64 (srcBase + 128 + 2 * cursor (nextBase 0xfff970 1)) at he
    rw [Nat.add_assoc, hcursor] at he
    exact he
  refine ⟨t, PSteps.of_eq ((((st.trans st0).trans st1).trans st14).trans stMt) cost cost, pMt, tSrc, t6,
    (tr _ (by decide)).trans hx4, eMt.2, ?_, ?_, ?_, hMt, ?_, tr⟩
  · exact keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 (keepTable (by decide) (by decide) m1 h0))
  · exact keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 h1)
  · exact keepTable (by decide) (by decide) mMt h14
  · intro a ha
    exact (mMt a (by omega)).trans ((m14 a (by omega)).trans ((m1 a (by omega)).trans ((m0 a (by omega)).trans (um a))))

/-- Verifier boot adds five initialization instructions before the shared table expander. -/

theorem run_body {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, Steps img s 7738 7738 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = 0xffe803#64 ∧
      TableAt t 0xffe4f0 r0Bytes ∧ TableAt t 0xffe5f0 r1Bytes ∧
      TableAt t 0xffe6f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  obtain ⟨t, st, rest⟩ := run_body_psteps (P := fun _ => True) hcode (fun _ _ => trivial)
    srcBase hsb_lo hsb_hi s hpc hx2 hx6 hx4 hx17 hx31 hsrc
  exact ⟨t, st.toSteps, rest⟩

theorem run {img : Image} {R : Word} (hcode : CodeAt img R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffdf0#64) (hin : BootAt s) :
    ∃ t, Steps img s 7743 7743 t ∧
      t.pc = R + 116#64 ∧
      t.getReg .x10 = 0xfffe7e#64 ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      t.getReg .x3 = 0xffe000#64 ∧
      t.getReg .x29 = 0xffe803#64 ∧ LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved (.x3 :: .x4 :: .x17 :: clobAll) s t := by
  have hmt_len : mtPacked.length = 142 := by decide +kernel
  have hmt_boot : ∀ i < 142, bootData.getD i 0#8 = mtPacked.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < mtPacked.length)]
  have hvf_boot : ∀ i < 377, bootData.getD (142 + i) 0#8 = vfData.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : mtPacked.length ≤ 142 + i), hmt_len, show 142 + i - 142 = i by omega]
  have hinitC : CodeAt img R initWords := by
    have h := CodeAt.sub hcode 0 5 (by decide)
    have he : (words.drop 0).take 5 = initWords := by decide +kernel
    rw [he] at h; simpa using h
  have hbodyC : CodeAt img (R + 20#64) bodyWords := by
    have h := CodeAt.sub hcode 5 24 (by decide)
    have he : (words.drop 5).take 24 = bodyWords := by decide +kernel
    rw [he] at h; exact h
  have st0 := symRun_reloc symInit indInit hinitC s hpc trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R - 0x1000#64))
  have hs1r : RegsPreserved [.x3, .x6, .x4, .x17, .x31] s s1 := SymState.regsPreserved presInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symInit.res]
  obtain ⟨t, stB, pt, t2, t6, t15, t29, tr0, tr1, tr14, tmt, tmem, tr⟩ :=
    run_body hbodyC 0xfffdf0 (by decide) (by decide) s1
      (by simp only [s1, SymState.toState_pc, symInit.res, E.eval]; have h0 := pc_reloc R 4116#64 0#64 20#64 (by decide); simpa using h0)
      ((hs1r .x2 (by decide)).trans hsp)
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by rw [getByte_of_memEq hs1m, hin i (by omega), hmt_boot i hi])
  refine ⟨t, st0.trans stB, by rw [pt]; exact pc_add_const R 20#64 96#64 116#64 (by decide), t2, t6, t15, ?_, t29, ?_,
    tr0, tr1, tr14, tmt, fun a ha => (tmem a ha).trans (hs1m a), hs1r.trans tr (by decide) (by decide)⟩
  · rw [tr .x3 (by decide)]
    rfl
  intro i hi
  have hkeep : t.getByte (BitVec.ofNat 64 (0xfffe7e + i)) = s.getByte (BitVec.ofNat 64 (0xfffe7e + i)) := by
    unfold MachineState.getByte
    rw [tmem _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))), hs1m]
  rw [hkeep, show 0xfffe7e + i = 0xfffdf0 + (142 + i) by omega, hin (142 + i) (by omega), hvf_boot i hi]

end ShrincsGolfCandidate.S2769.Machine.MtExpand

