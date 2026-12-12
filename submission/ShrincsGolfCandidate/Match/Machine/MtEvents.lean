import ShrincsGolfCandidate.Match.Machine.NibbleTail

/-! The relocatable mask and correction loop shared by signer and verifier startup. -/

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

open ShrincsGolfCandidate.S2769.Machine.NibbleTail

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

theorem skipEvent {img : Image} {pc : Word} (hcode : CodeAt img pc eventCode)
    (s : MachineState) (hpc : s.pc = pc) (hskip : s.getReg .x6 ≠ s.getReg .x29) :
    SafeSteps img s 1 1 (s.setPC (pc + 24#64)) := by
  have hf : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  refine SafeSteps.step hf ?_ trivial (SafeSteps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hskip, hpc, signExtend13]

theorem applyEvent {img : Image} {pc : Word} (hcode : CodeAt img pc eventCode)
    (s : MachineState) (hpc : s.pc = pc) (hevent : s.getReg .x6 = s.getReg .x29)
    (hdelta : accessValid (s.getReg .x10) 1 = true)
    (hgap : accessValid (s.getReg .x10 + 1#64) 1 = true)
    (hsfd : SafeWord (s.getReg .x10)) (hsfg : SafeWord (s.getReg .x10 + 1#64)) :
    SafeSteps img s 6 6 (eventWrite s) := by
  let s1 := s.setPC (pc + 4#64)
  have f0 : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  have st0 : SafeSteps img s 1 1 s1 := by
    refine SafeSteps.step f0 ?_ trivial (SafeSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hevent, hpc, s1]
  let event := s.getReg .x10
  let delta := (s.getByte event).zeroExtend 64
  let gap := (s.getByte (event + 1#64)).zeroExtend 64
  let s2 := (s.setReg .x7 delta).setPC (pc + 8#64)
  have f1 : fetch img s1 = some (.base (.LBU .x7 .x10 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 _ rfl s1 (by rfl)]; rfl
  have st1 : SafeSteps img s1 1 1 s2 := by
    have hvalid : accessValid (s1.getReg .x10 + signExtend12 0#12) 1 = true := by
      simpa [s1, signExtend12] using hdelta
    have hsf : SafeWord (s1.getReg .x10 + signExtend12 0#12) := by
      simpa [s1, signExtend12] using hsfd
    simpa [s1, s2, delta, event, signExtend12, BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 from rfl] using SafeSteps.of_lbu f1 hvalid hsf
  let s3 := ((s.setReg .x7 delta).setReg .x28 (s.getReg .x28 + delta)).setPC (pc + 12#64)
  have f2 : fetch img s2 = some (.base (.ADD .x28 .x28 .x7)) := by
    rw [CodeAt.fetch_at hcode 2 _ rfl s2 (by rfl)]; rfl
  have st2 : SafeSteps img s2 1 1 s3 := by
    refine SafeSteps.step f2 ?_ trivial (SafeSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s2, s3, pc_add_const pc 8#64 4#64 12#64 rfl]
  let s4 := (s3.setReg .x29 gap).setPC (pc + 16#64)
  have f3 : fetch img s3 = some (.base (.LBU .x29 .x10 1#12)) := by
    rw [CodeAt.fetch_at hcode 3 _ rfl s3 (by rfl)]; rfl
  have st3 : SafeSteps img s3 1 1 s4 := by
    have hvalid : accessValid (s3.getReg .x10 + signExtend12 1#12) 1 = true := by
      simpa [s3, signExtend12] using hgap
    have hsf : SafeWord (s3.getReg .x10 + signExtend12 1#12) := by
      simpa [s3, signExtend12] using hsfg
    simpa [s4, s3, gap, event, signExtend12, pc_add_const pc 12#64 4#64 16#64 rfl] using SafeSteps.of_lbu f3 hvalid hsf
  let s5 := (s3.setReg .x29 (s.getReg .x6 + gap)).setPC (pc + 20#64)
  have f4 : fetch img s4 = some (.base (.ADD .x29 .x6 .x29)) := by
    rw [CodeAt.fetch_at hcode 4 _ rfl s4 (by rfl)]; rfl
  have st4 : SafeSteps img s4 1 1 s5 := by
    refine SafeSteps.step f4 ?_ trivial (SafeSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s4, s5, s3, pc_add_const pc 16#64 4#64 20#64 rfl]
  have f5 : fetch img s5 = some (.base (.ADDI .x10 .x10 2#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ rfl s5 (by rfl)]; rfl
  have st5 : SafeSteps img s5 1 1 (eventWrite s) := by
    refine SafeSteps.step f5 ?_ trivial (SafeSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s5, s3, eventWrite,
      signExtend12, event, delta, gap, hpc, pc_add_const pc 20#64 4#64 24#64 rfl]
  exact (((((st0.trans st1).trans st2).trans st3).trans st4).trans st5)

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

def eventAddr : Nat → Nat
  | 0 => 0xffe5ab
  | 1 => 0xffe6aa
  | 2 => 0xffe70e
  | 3 => 0xffe7a0
  | 4 => 0xffe7b8
  | 5 => 0xffe7ce
  | 6 => 0xffe7e0
  | _ => 0xffe7f0

def cursor (addr : Nat) : Nat :=
  if addr ≤ eventAddr 0 then 0
  else if addr ≤ eventAddr 1 then 1
  else if addr ≤ eventAddr 2 then 2
  else if addr ≤ eventAddr 3 then 3
  else if addr ≤ eventAddr 4 then 4
  else if addr ≤ eventAddr 5 then 5
  else if addr ≤ eventAddr 6 then 6
  else 7

def eventData : List Byte := [3#8, 255#8, 0#8, 100#8, 1#8, 146#8, 1#8, 24#8, 2#8, 22#8, 3#8, 18#8, 4#8, 16#8]

def deltaAt (addr : Nat) : Word :=
  let p := cursor addr
  if p < 7 ∧ addr = eventAddr p then (eventData.getD (2 * p) 0#8).zeroExtend 64 else 0#64

set_option maxHeartbeats 1800000 in
theorem cursor_step (addr : Nat) :
    cursor (addr + 1) = cursor addr + if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 1 else 0 := by
  unfold cursor
  simp only [eventAddr]
  split_ifs <;> simp_all <;> omega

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
  unfold eventAddr
  split <;> decide

def EventState (src addr : Nat) (s : MachineState) : Prop :=
  s.getReg .x10 = BitVec.ofNat 64 (src + 2 * cursor addr) ∧
  s.getReg .x29 = BitVec.ofNat 64 (eventAddr (cursor addr))

def eventCycles (addr : Nat) : Nat :=
  if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 6 else 1

theorem cursor_mono : Monotone cursor := by
  intro a b hab
  unfold cursor
  split_ifs <;> omega

theorem eventCycles_eq (addr : Nat) :
    eventCycles addr = 1 + 5 * (cursor (addr + 1) - cursor addr) := by
  rw [cursor_step]
  unfold eventCycles
  split_ifs <;> omega

theorem eventTransition {img : Image} {pc : Word} (hcode : CodeAt img pc eventCode)
    (s : MachineState) (hpc : s.pc = pc) (src addr : Nat)
    (hslo : VM_HI ≤ src) (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, SafeSteps img s (eventCycles addr) (eventCycles addr) t ∧ t.pc = pc + 24#64 ∧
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
    refine ⟨eventWrite s, by
        rw [eventCycles, if_pos hh]
        exact applyEvent hcode s hpc dst vd vg
          (Or.inr (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega))
          (Or.inr (by rw [ptr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega)),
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
    exact ⟨s.setPC (pc + 24#64), by simpa [eventCycles, hn] using skipEvent hcode s hpc dst,
      rfl, by simpa [EventState, nxt] using And.intro h10 h29, by simp [deltaAt, hn],
      setPC_regsPreserved _ _ _, fun _ => rfl⟩


end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

def bitCode : List (BitVec 32) :=
  [0x0012f393#32, 0x007e0e33#32] ++ eventCode ++
    [0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0xfd129ae3#32]

private def prepCode := bitCode.take 2
private def tailCode := bitCode.drop 9

shrincs_block bitPrep := symRun {} prepCode 0x1000#64 3
shrincs_block bitTail := symRun {} tailCode 0x1000#64 5

private theorem indepPrep : allPcIndep prepCode = true := rfl
private theorem indepTail : allPcIndep tailCode = true := rfl

theorem bitStep {img : Image} {pc : Word} (hcode : CodeAt img pc bitCode)
    (s : MachineState) (hpc : s.pc = pc) (src addr : Nat)
    (hslo : VM_HI ≤ src) (hs : src + 14 ≤ MEMORY_BYTES) (halo : VM_HI ≤ addr) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, SafeSteps img s (6 + eventCycles addr) (6 + eventCycles addr) t ∧
      t.pc = (if s.getReg .x5 >>> 1 = s.getReg .x17 then pc + 48#64 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (addr + 1) ∧
      t.getReg .x5 = s.getReg .x5 >>> 1 ∧
      t.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) + deltaAt addr ∧
      EventState src (addr + 1) t ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t ∧
      ∀ a, t.getMem a =
        (s.setByte (BitVec.ofNat 64 addr) ((t.getReg .x28).truncate 8)).getMem a := by
  have pcode : CodeAt img pc prepCode := by simpa [prepCode] using CodeAt.sub hcode 0 2 (by decide)
  have stP := symRun_safe_reloc bitPrep indepPrep pcode s hpc trivial
  let u := bitPrep.res.st.toState s (bitPrep.res.pc.eval s + (pc - 0x1000#64))
  have pU : u.pc = pc + 8#64 := by
    change 4104#64 + (pc - 0x1000#64) = _
    simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)
  have rU : RegsPreserved [.x7, .x28] s u := SymState.regsPreserved (by decide) s _
  have mU : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) := rfl
  have ecode : CodeAt img (pc + 8#64) eventCode := CodeAt.sub hcode 2 6 (by decide)
  have heU : EventState src addr u := ⟨(rU _ (by decide)).trans he.1, (rU _ (by decide)).trans he.2⟩
  obtain ⟨v, stE, pV, heV, v28, rV, mV⟩ := eventTransition ecode u pU src addr hslo hs ha hSent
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
  have stS := SafeSteps.of_sb fS hv
    (Or.inr (by rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]; exact halo))
  let w := (v.setByte (v.getReg .x6 + signExtend12 0#12) ((v.getReg .x28).truncate 8)).setPC (v.pc + 4#64)
  have pW : w.pc = pc + 36#64 := by
    change v.pc + 4#64 = _
    rw [hpcV, pc_add_const pc 32#64 4#64 36#64 rfl]
  have rW : RegsPreserved [] v w := fun _ _ => rfl
  have tcode : CodeAt img (pc + 36#64) tailCode := CodeAt.sub hcode 9 3 (by decide)
  have stT := symRun_safe_reloc bitTail indepTail tcode w pW trivial
  let t := bitTail.res.st.toState w (bitTail.res.pc.eval w + (pc + 36#64 - 0x1000#64))
  have rT : RegsPreserved [.x5, .x6] w t := SymState.regsPreserved (by decide) w _
  have mT : ∀ a, t.getMem a = w.getMem a := fun _ => rfl
  have w5 : w.getReg .x5 = s.getReg .x5 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have w17 : w.getReg .x17 = s.getReg .x17 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have t28 : t.getReg .x28 = v.getReg .x28 := (rT _ (by decide)).trans (rW _ (by decide))
  have joined := (((stP.trans stE).trans stS).trans stT)
  have H : 2 + eventCycles addr + 1 + 3 = 6 + eventCycles addr := by omega
  refine ⟨t, SafeSteps.of_eq joined H H, ?_, ?_, ?_, (t28.trans v28).trans (by rw [u28]), ?_, ?_, ?_⟩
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
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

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

theorem byteLoop {img : Image} {pc : Word} (hcode : CodeAt img pc bitCode)
    (src base : Nat) (mask : Byte) (start : Word) (hblo : VM_HI ≤ base) (hs : src + 14 ≤ MEMORY_BYTES)
    (hb : base + 8 ≤ src) (hal : base % 8 = 0)
    (hSent : eventAddr 7 < base ∨ base + 8 ≤ eventAddr 7) :
    ∀ (n i : Nat) (s : MachineState), 0 < n → i + n = 8 → s.pc = pc →
    s.getReg .x6 = BitVec.ofNat 64 (base + i) → s.getReg .x5 = maskShift mask i →
    s.getReg .x17 = 1#64 → s.getReg .x28 = byteAccum mask base start i →
    EventState src (base + i) s →
    (∀ j < 14, s.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8) →
    (∀ j < i, s.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum mask base start (j + 1)).truncate 8) →
    ∃ t, SafeSteps img s (byteCycles base i n) (byteCycles base i n) t ∧ t.pc = pc + 48#64 ∧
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
    obtain ⟨u, st, up, u6, u5, u28, eu, ru, mu⟩ := bitStep hcode s hp src (base + i) (by omega) hs (by omega) ha sent h6 he hd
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
      refine ⟨u, SafeSteps.of_eq st ?_ ?_, up, u6, u28, eu, ru, uOut, uMem⟩ <;>
        simpa [byteCycles] using costSplit
    | succ n =>
      have hh : maskShift mask (i + 1) ≠ 1#64 := fun h =>
        (by omega : i + 1 ≠ 8) ((maskShift_marker mask (i + 1) (by omega)).1 h)
      rw [if_neg hh] at up
      obtain ⟨t, stT, tp, t6, t28, te, tr, tout, tm⟩ := ih (i + 1) u (by omega) (by omega)
        up u6 u5 ((ru _ (by decide)).trans h17) u28 eu uData uOut
      exact ⟨t, SafeSteps.of_eq (st.trans stT) costSplit costSplit, tp, t6, t28, te,
        ru.trans tr (fun _ h => h) (fun _ h => h), tout, fun a ha => (tm a ha).trans (uMem a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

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

theorem tableLoop {img : Image} {pc : Word} (hcode : CodeAt img pc tableCode)
    (src masksBase base : Nat) (masks : Nat → Byte)
    (hblo : VM_HI ≤ base) (hs : src + 14 ≤ MEMORY_BYTES) (hm : masksBase + 32 ≤ MEMORY_BYTES)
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
    ∃ t, SafeSteps img s (tableCycles base j n) (tableCycles base j n) t ∧ t.pc = pc + 64#64 ∧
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
    have stL : SafeSteps img s 1 1 a := SafeSteps.of_lbu fL vL
      (Or.inr (by rw [hs2, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega))
    have ap : a.pc = pc + 4#64 := by simp [a, hpc]
    have a5 : a.getReg .x5 = (masks j).zeroExtend 64 := by simp [a, hs2, hdata j (by omega)]
    have ar : RegsPreserved [.x5] s a := fun r hr => by
      simp only [a, getReg_setPC_simp, getReg_setReg_simp, List.mem_singleton] at hr ⊢
      simp [hr]
    have am : ∀ w, a.getMem w = s.getMem w := fun _ => rfl
    have pcode : CodeAt img (pc + 4#64) readMaskTail := CodeAt.sub hcode 1 2 (by decide)
    have stP := symRun_safe_reloc readMask (by decide) pcode a ap trivial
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
    obtain ⟨v, stB, vp, v6, v28, ve, vr, vout, vm⟩ := byteLoop bcode src off (masks j)
      (tableAccum masks base j) (by dsimp [off]; omega) hs (by dsimp [off]; omega) (by dsimp [off]; omega) hbSent 8 0 b
      (by decide) (by decide) bp (by simpa using (br _ (by decide)).trans h6) b5
      ((br _ (by decide)).trans h17) ((br _ (by decide)).trans h28)
      (by simpa using bE) (fun i hi => (getByte_of_memEq bm _).trans (hd i hi)) (by simp)
    have vNext : off + 8 = base + 8 * (j + 1) := by dsimp [off]; omega
    rw [vNext] at v6 ve
    have vp' : v.pc = pc + 60#64 := vp.trans (pc_add_const pc 12#64 48#64 60#64 rfl)
    have tcode : CodeAt img (pc + 60#64) tableBranch := CodeAt.sub hcode 15 1 (by decide)
    have stT := symRun_safe_reloc repeatTable (by decide) tcode v vp' trivial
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
    have stAll : SafeSteps img s (1 + 2 + byteCycles off 0 8 + 1) (1 + 2 + byteCycles off 0 8 + 1) t :=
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
      exact ⟨t, SafeSteps.of_eq stAll costSplit costSplit, tp, t2, t6, tE, tr, tOut, subFrame⟩
    | succ n =>
      have hne : BitVec.ofNat 64 (base + 8 * (j + 1)) ≠ BitVec.ofNat 64 (base + 256) :=
        ofNat_ne (by omega) (by unfold MEMORY_BYTES at hm; omega) (by unfold MEMORY_BYTES at hm; omega)
      have tp : t.pc = pc := by
        simpa [hne, pc_reloc pc 4036#64 60#64 0#64 (by decide)] using tp_raw
      obtain ⟨u, stU, up, u2, u6, ue, ur, uout, um⟩ := ih (j + 1) t (by omega) (by omega)
        tp t2 t6 ((tr _ (by decide)).trans h17) t28 ((tr _ (by decide)).trans h30) tE
        (fun i hi => (srcUnder src i hSrc (by omega)).trans (hd i hi))
        (fun i hi => (srcUnder masksBase i hMasks (by omega)).trans (hdata i hi)) tOut
      exact ⟨u, SafeSteps.of_eq (stAll.trans stU) costSplit costSplit, up, u2, u6, ue,
        tr.trans ur (fun _ h => h) (fun _ h => h), uout, fun a ha => (um a ha).trans (subFrame a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.NibbleTail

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

theorem enterTable {img : Image} {pc : Word} (hcode : CodeAt img pc tableEntryCode)
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h17 : s.getReg .x17 = 1#64)
    (h4 : s.getReg .x4 = 0x1000000#64) :
    ∃ t, SafeSteps img s (entryCycles k) (entryCycles k) t ∧ t.pc = pc + 8#64 ∧
      t.getReg .x6 = (if k = 1 then 0xfff970#64 else s.getReg .x6) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have selectCode : CodeAt img pc tableSelect := by
    simpa [tableSelect] using CodeAt.sub hcode 0 1 (by decide)
  have st := symRun_safe_reloc selectTable (by decide) selectCode s hpc trivial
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
    have stM := symRun_safe_reloc loadMtBase (by decide) loadCode u up trivial
    let t := loadMtBase.res.st.toState u (loadMtBase.res.pc.eval u + (pc + 4#64 - 0x1000#64))
    have tr : RegsPreserved [.x6] u t := SymState.regsPreserved (by decide) u _
    have tc : entryCycles k = 2 := if_pos h
    refine ⟨t, SafeSteps.of_eq (st.trans stM) tc.symm tc.symm, ?_, ?_,
      ur.trans tr (by decide) (by decide), fun a => um a⟩
    · change 4100#64 + (pc + 4#64 - 0x1000#64) = _
      bv_omega
    · rw [if_pos h]
      change u.getReg .x4 + 0xfffffffffffff970#64 = _
      rw [ur _ (by decide), h4]
      decide
  · rw [if_neg h] at up ⊢
    have tc : entryCycles k = 1 := if_neg h
    exact ⟨u, SafeSteps.of_eq st tc.symm tc.symm, up, ur _ (by decide), ur.mono (by decide), um⟩

theorem setupTable {img : Image} {pc : Word} (hcode : CodeAt img pc tableSetupCode)
    (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, SafeSteps img s 2 2 t ∧ t.pc = pc + 8#64 ∧ t.getReg .x28 = 0#64 ∧
      t.getReg .x30 = s.getReg .x6 + 256#64 ∧ RegsPreserved [.x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_safe_reloc tableSetup (by decide) hcode s hpc trivial
  let t := tableSetup.res.st.toState s (tableSetup.res.pc.eval s + (pc - 0x1000#64))
  refine ⟨t, st, ?_, rfl, rfl, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  change 4104#64 + (pc - 0x1000#64) = _
  simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)

theorem finishTable {img : Image} {pc : Word} (hcode : CodeAt img pc tableEndCode)
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, SafeSteps img s 2 2 t ∧ t.pc = (if k = 1 then pc + 8#64 else pc - 80#64) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ RegsPreserved [.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_safe_reloc countTable (by decide) hcode s hpc trivial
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
