import ShrincsGolfCandidate.S2795.Machine.Base

/-! # Global pointer symbolic execution helpers (`x3 = 0x1800`, `x4 = 0x1000000`) -/

namespace ShrincsGolfCandidate.S2769.Machine.GpRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

abbrev GP3 : Word := 0x1800#64
abbrev GP4 : Word := 0x1000000#64

def GpOk (g3 g4 : Word) (s : MachineState) : Prop :=
  s.getReg .x3 = g3 ∧ s.getReg .x4 = g4

def Gp3Ok (g3 : Word) (s : MachineState) : Prop :=
  s.getReg .x3 = g3

theorem GpOk.of_regsPreserved {g3 g4 : Word} {clob : List Reg} {s t : MachineState}
    (h : GpOk g3 g4 s) (hr : RegsPreserved clob s t)
    (h3 : .x3 ∉ clob) (h4 : .x4 ∉ clob) : GpOk g3 g4 t :=
  ⟨(hr .x3 h3).trans h.1, (hr .x4 h4).trans h.2⟩

theorem Gp3Ok.of_regsPreserved {g3 : Word} {clob : List Reg} {s t : MachineState}
    (h : Gp3Ok g3 s) (hr : RegsPreserved clob s t) (h3 : .x3 ∉ clob) : Gp3Ok g3 t :=
  (hr .x3 h3).trans h

theorem GpOk.toGp3 {g3 g4 : Word} {s : MachineState} (h : GpOk g3 g4 s) : Gp3Ok g3 s := h.1

def SymState.initGP (g3 g4 : Word) : SymState :=
  ⟨(RegFile.init.set .x3 (.c g3)).set .x4 (.c g4), [], []⟩

def SymState.initGP3 (g3 : Word) : SymState :=
  ⟨RegFile.init.set .x3 (.c g3), [], []⟩

private theorem gp_reg_eq {rf : RegFile} {r r' : Reg} {e : E} (hne : r ≠ r') :
    (rf.set r' e).get r = rf.get r := by
  cases r <;> cases r' <;> simp_all [RegFile.set, RegFile.get]

private theorem gp_reg_self {rf : RegFile} {r : Reg} {e : E} (h0 : r ≠ .x0) :
    (rf.set r e).get r = e := by
  cases r <;> simp_all [RegFile.set, RegFile.get]

private theorem gp_state_ext {s t : MachineState}
    (hr : s.regs = t.regs) (hm : s.mem = t.mem) (hp : s.pc = t.pc)
    (hco : s.code = t.code) (hcm : s.committed = t.committed)
    (hpv : s.publicValues = t.publicValues) (hpi : s.privateInput = t.privateInput)
    (hib : s.inputBufBase = t.inputBufBase) : s = t := by
  cases s; cases t; simp_all

theorem SymState.initGP_toState {g3 g4 : Word} {s : MachineState} {pc : Word}
    (hgp : GpOk g3 g4 s) (hpc : s.pc = pc) :
    (SymState.initGP g3 g4).toState s pc = s := by
  refine gp_state_ext ?_ (funext fun _ => rfl) hpc.symm rfl rfl rfl rfl rfl
  funext r
  simp only [SymState.toState, SymState.initGP]
  by_cases h0 : r = .x0
  · subst h0; simp
  · by_cases h4 : r = .x4
    · subst h4; rw [gp_reg_self (by decide), if_neg h0]; exact hgp.2.symm
    · by_cases h3 : r = .x3
      · subst h3; rw [gp_reg_eq (by decide), gp_reg_self (by decide), if_neg h0]; exact hgp.1.symm
      · rw [gp_reg_eq h4, gp_reg_eq h3, if_neg h0]
        have : RegFile.init.get r = .reg r := by cases r <;> first | exact absurd rfl h0 | rfl
        rw [this]; simp [E.eval, MachineState.getReg]

theorem SymState.initGP3_toState {g3 : Word} {s : MachineState} {pc : Word}
    (hgp : Gp3Ok g3 s) (hpc : s.pc = pc) :
    (SymState.initGP3 g3).toState s pc = s := by
  refine gp_state_ext ?_ (funext fun _ => rfl) hpc.symm rfl rfl rfl rfl rfl
  funext r
  simp only [SymState.toState, SymState.initGP3]
  by_cases h0 : r = .x0
  · subst h0; simp
  · by_cases h3 : r = .x3
    · subst h3; rw [gp_reg_self (by decide), if_neg h0]; exact hgp.symm
    · rw [gp_reg_eq h3, if_neg h0]
      have : RegFile.init.get r = .reg r := by cases r <;> first | exact absurd rfl h0 | rfl
      rw [this]; simp [E.eval, MachineState.getReg]

def symRunGP (cfg : Config) (g3 g4 : Word) (code : List (BitVec 32)) (pc : Word) (fuel : Nat) :
    Option Result :=
  symRunAux cfg code pc fuel (SymState.initGP g3 g4)

def symRunGP3 (cfg : Config) (g3 : Word) (code : List (BitVec 32)) (pc : Word) (fuel : Nat) :
    Option Result :=
  symRunAux cfg code pc fuel (SymState.initGP3 g3)

theorem symRunGP_sound {cfg : Config} {g3 g4 : Word} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} {image : Image}
    (hrun : symRunGP cfg g3 g4 code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState)
    (hpc : s.pc = pc) (hgp : GpOk g3 g4 s) (ho : r.obligs s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  have h := (symRunAux_sound cfg image s code pc fuel (SymState.initGP g3 g4) r hrun hcode
    ((Oblig.all_iff s _).mp ho)).1
  rwa [SymState.initGP_toState hgp hpc] at h

theorem symRunGP3_sound {cfg : Config} {g3 : Word} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} {image : Image}
    (hrun : symRunGP3 cfg g3 code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState)
    (hpc : s.pc = pc) (hgp : Gp3Ok g3 s) (ho : r.obligs s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  have h := (symRunAux_sound cfg image s code pc fuel (SymState.initGP3 g3) r hrun hcode
    ((Oblig.all_iff s _).mp ho)).1
  rwa [SymState.initGP3_toState hgp hpc] at h

theorem symRunGP_ecall {cfg : Config} {g3 g4 : Word} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} {image : Image}
    (hrun : symRunGP cfg g3 g4 code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState)
    (hpc : s.pc = pc) (hgp : GpOk g3 g4 s) (ho : r.obligs s)
    (hec : r.stop = .ecall) :
    Steps image s r.steps r.cycles (r.toState s) ∧
      fetch image (r.toState s) = some (.base .ECALL) := by
  have h := symRunAux_sound cfg image s code pc fuel (SymState.initGP g3 g4) r hrun hcode
    ((Oblig.all_iff s _).mp ho)
  rw [SymState.initGP_toState hgp hpc] at h
  exact ⟨h.1, h.2.2 hec⟩

theorem symRunGP3_ecall {cfg : Config} {g3 : Word} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} {image : Image}
    (hrun : symRunGP3 cfg g3 code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState)
    (hpc : s.pc = pc) (hgp : Gp3Ok g3 s) (ho : r.obligs s)
    (hec : r.stop = .ecall) :
    Steps image s r.steps r.cycles (r.toState s) ∧
      fetch image (r.toState s) = some (.base .ECALL) := by
  have h := symRunAux_sound cfg image s code pc fuel (SymState.initGP3 g3) r hrun hcode
    ((Oblig.all_iff s _).mp ho)
  rw [SymState.initGP3_toState hgp hpc] at h
  exact ⟨h.1, h.2.2 hec⟩

private theorem obligs_setPC (r : Result) (s : MachineState) (pc : Word) :
    r.obligs (s.setPC pc) ↔ r.obligs s := by
  simp only [Result.obligs, Oblig.all_iff]
  exact ⟨fun h o hm => (Oblig.holds_setPC s pc o).mp (h o hm),
    fun h o hm => (Oblig.holds_setPC s pc o).mpr (h o hm)⟩

private theorem setPC_reloc_eq (s : MachineState) {base : Word} (hpc : s.pc = base) :
    ((s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (base - 0x1000#64))) = s := by
  cases s
  simp only [MachineState.setPC] at hpc ⊢
  congr 1; simp only [hpc]; rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem toState_reloc_eq (r : Result) (s : MachineState) (base : Word) :
    ((r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (base - 0x1000#64))) =
      r.st.toState s (r.pc.eval s + (base - 0x1000#64)) := by
  apply gp_state_ext
  · funext x
    simp only [Result.toState, SymState.toState, MachineState.setPC]
    by_cases h0 : x = .x0
    · subst h0; rfl
    · simp only [if_neg h0]
      exact E.eval_setPC s (0x1000#64) (r.st.regs.get x)
  · funext a
    simp only [Result.toState, SymState.toState]
    exact memEval_setPC s (0x1000#64) r.st.mem a
  · simp only [Result.toState, SymState.toState]
    exact congrArg (· + (base - 0x1000#64)) (E.eval_setPC s (0x1000#64) r.pc)
  all_goals rfl

theorem symRunGP_reloc {cfg : Config} {g3 g4 : Word} {sub : List (BitVec 32)} {fuel : Nat} {r : Result}
    (hrun : symRunGP cfg g3 g4 sub 0x1000#64 fuel = some r) (hind : allPcIndep sub = true)
    {image : Image} {base : Word} (hcode : CodeAt image base sub) (s : MachineState)
    (hpc : s.pc = base) (hgp : GpOk g3 g4 s) (ho : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (base - 0x1000#64))) := by
  have hb1 := hcode.1; have hb3 := hcode.2.2.1
  have hgp' : GpOk g3 g4 (s.setPC 0x1000#64) :=
    ⟨(MachineState.getReg_setPC).trans hgp.1, (MachineState.getReg_setPC).trans hgp.2⟩
  have hs := symRunGP_sound hrun (CodeAt.self sub (by omega)) (s.setPC 0x1000#64) rfl hgp'
    ((obligs_setPC r s 0x1000#64).mpr ho)
  have hrel := Steps.relocate hcode hind hs
  rwa [setPC_reloc_eq s hpc, toState_reloc_eq r s base] at hrel

theorem symRunGP3_reloc {cfg : Config} {g3 : Word} {sub : List (BitVec 32)} {fuel : Nat} {r : Result}
    (hrun : symRunGP3 cfg g3 sub 0x1000#64 fuel = some r) (hind : allPcIndep sub = true)
    {image : Image} {base : Word} (hcode : CodeAt image base sub) (s : MachineState)
    (hpc : s.pc = base) (hgp : Gp3Ok g3 s) (ho : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (base - 0x1000#64))) := by
  have hb1 := hcode.1; have hb3 := hcode.2.2.1
  have hgp' : Gp3Ok g3 (s.setPC 0x1000#64) := (MachineState.getReg_setPC).trans hgp
  have hs := symRunGP3_sound hrun (CodeAt.self sub (by omega)) (s.setPC 0x1000#64) rfl hgp'
    ((obligs_setPC r s 0x1000#64).mpr ho)
  have hrel := Steps.relocate hcode hind hs
  rwa [setPC_reloc_eq s hpc, toState_reloc_eq r s base] at hrel

private def gpNonZeroRegs : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private theorem gp_mem_nonZero {r : Reg} (hr0 : r ≠ .x0) : r ∈ gpNonZeroRegs := by
  cases r <;> first | exact absurd rfl hr0 | decide

def regPreservedGP (g3 g4 : Word) (clob : List Reg) (rf : RegFile) : Bool :=
  gpNonZeroRegs.all fun r =>
    if clob.elem r then true
    else if r == .x3 then E.beq (rf.get r) (.c g3)
    else if r == .x4 then E.beq (rf.get r) (.c g4)
    else E.beq (rf.get r) (.reg r)

def regPreservedGP3 (g3 : Word) (clob : List Reg) (rf : RegFile) : Bool :=
  gpNonZeroRegs.all fun r =>
    if clob.elem r then true
    else if r == .x3 then E.beq (rf.get r) (.c g3)
    else E.beq (rf.get r) (.reg r)

theorem SymState.regsPreservedGP {g3 g4 : Word} {clob : List Reg} {st : SymState}
    (h : regPreservedGP g3 g4 clob st.regs = true) (s : MachineState) (pc : Word)
    (hgp : GpOk g3 g4 s) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; rfl
  · have hmem := gp_mem_nonZero h0
    have ha := List.all_eq_true.mp h r hmem
    have hnel : clob.elem r = false := by
      cases hc : clob.elem r
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hc) hr
    rw [hnel, if_neg Bool.false_ne_true] at ha
    have hg : s.getReg r = s.regs r := by simp [MachineState.getReg]
    simp only [SymState.toState, MachineState.getReg, if_neg h0]
    by_cases h3 : r = .x3
    · subst h3
      have he : st.regs.get .x3 = .c g3 := E.beq_eq (by simpa using ha)
      rw [he, E.eval]; exact hgp.1.symm
    · have h3f : (r == .x3) = false := beq_false_of_ne h3
      rw [h3f, if_neg Bool.false_ne_true] at ha
      by_cases h4 : r = .x4
      · subst h4
        have he : st.regs.get .x4 = .c g4 := E.beq_eq (by simpa using ha)
        rw [he, E.eval]; exact hgp.2.symm
      · have h4f : (r == .x4) = false := beq_false_of_ne h4
        rw [h4f, if_neg Bool.false_ne_true] at ha
        have he : st.regs.get r = .reg r := E.beq_eq ha
        rw [he, E.eval, hg]

theorem SymState.regsPreservedGP3 {g3 : Word} {clob : List Reg} {st : SymState}
    (h : regPreservedGP3 g3 clob st.regs = true) (s : MachineState) (pc : Word)
    (hgp : Gp3Ok g3 s) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; rfl
  · have hmem := gp_mem_nonZero h0
    have ha := List.all_eq_true.mp h r hmem
    have hnel : clob.elem r = false := by
      cases hc : clob.elem r
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hc) hr
    rw [hnel, if_neg Bool.false_ne_true] at ha
    have hg : s.getReg r = s.regs r := by simp [MachineState.getReg]
    simp only [SymState.toState, MachineState.getReg, if_neg h0]
    by_cases h3 : r = .x3
    · subst h3
      have he : st.regs.get .x3 = .c g3 := E.beq_eq (by simpa using ha)
      rw [he, E.eval]; exact hgp.symm
    · have h3f : (r == .x3) = false := beq_false_of_ne h3
      rw [h3f, if_neg Bool.false_ne_true] at ha
      have he : st.regs.get r = .reg r := E.beq_eq ha
      rw [he, E.eval, hg]

end ShrincsGolfCandidate.S2769.Machine.GpRun
