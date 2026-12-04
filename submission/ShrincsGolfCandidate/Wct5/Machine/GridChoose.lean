import ShrincsGolfCandidate.Wct5.Machine.Helpers
namespace ShrincsGolfCandidate.Wct5.Machine.GridChoose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Helpers
set_option maxRecDepth 12000

def chooseCode : List (BitVec 32) := [0x00000513#32,0x036ae263#32,0x00100513#32,0x00100593#32,0x000a8613#32,0x02c50533#32,0x02b55533#32,0xfff60613#32,0x00158593#32,0xfebb78e3#32,0x00038067#32]
private def init (n k : Nat) : SymState := {SymState.init with regs := (RegFile.init.set .x21 (.c (BitVec.ofNat 64 n))).set .x22 (.c (BitVec.ofNat 64 k))}
private def calcRun (n k : Nat) : Option Result := pathRun {} ⟨chooseCode.take 10,[]⟩ 0x1028#64 32 0x1000#64 (init n k)
private def ok (n k : Nat) (r : Result) : Bool :=
 E.beq r.pc (.c 0x1028#64) && E.beq (r.st.regs.get .x10) (.c (BitVec.ofNat 64 (n.choose k))) &&
 E.beq (r.st.regs.get .x21) (.c (BitVec.ofNat 64 n)) && E.beq (r.st.regs.get .x22) (.c (BitVec.ofNat 64 k)) &&
 regFilePreserved [.x10,.x11,.x12,.x21,.x22] r.st.regs && r.st.mem.isEmpty && r.st.obl.isEmpty && (r.steps ≤ 30) && (r.cycles ≤ 60)
private def checked (n k : Nat) : Bool := match calcRun n k with | none => false | some r => ok n k r
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem allChecked : ∀ (n : Fin 105) (j : Fin 5), checked n.val (j.val+1) = true := by decide

private theorem spec_of_checked {image : Image} {pc : Word} (hcode : CodeAt image pc chooseCode)
    (s : MachineState) (hpc : s.pc = pc) (n k : Nat)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 n) (hs22 : s.getReg .x22 = BitVec.ofNat 64 k)
    (hc : checked n k = true) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps image s steps cycles t ∧
      steps ≤ 31 ∧ cycles ≤ 61 ∧ t.pc = (s.getReg .x7 &&& ~~~1#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (n.choose k) ∧
      RegsPreserved [.x10,.x11,.x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases hr : calcRun n k with
  | none => simp [checked,hr] at hc
  | some r =>
    have hh : ok n k r = true := by simpa only [checked,hr] using hc
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    obtain ⟨hpcR,h10,h21,h22,hpres,hm,ho,hstc,hcyc⟩ := hh
    have hmem : r.st.mem = [] := by simpa using hm
    have hob : r.st.obl = [] := by simpa using ho
    have hpath := (pathRun_sound {} ⟨chooseCode.take 10,[]⟩ 0x1028#64 (s.setPC 0x1000#64) 32
      0x1000#64 (init n k) r hr (by simp [hob])).1
    have hinit : (init n k).toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 := by
      apply MachineState.ext' <;> try rfl
      funext reg
      cases reg <;> first | rfl | exact hs21.symm | exact hs22.symm
    rw [hinit] at hpath
    have hat : CodeAt image pc (chooseCode.take 10) := by
      simpa only [List.drop_zero,show BitVec.ofNat 64 (4*0) = 0#64 by rfl,BitVec.add_zero] using
        CodeAt.sub hcode 0 10 (by decide)
    have hrel := Steps.relocate hat (by decide) hpath
    have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
      change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
      rw [BitVec.add_comm,BitVec.sub_add_cancel,← hpc]; cases s; rfl
    set mid := r.st.toState s (pc + 40#64)
    have hend : (r.toState (s.setPC 0x1000#64)).setPC ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) = mid := by
      simp only [mid,Result.toState,SymState.toState_setPC,SymState.toState_pc,E.beq_eq hpcR,E.eval,SymState.toState_setPC_base]
      congr 1
      exact bv_reloc_pc0 pc 40#64
    rw [hstart,hend] at hrel
    have hfetch : fetch image mid = some (.base (.JALR .x0 .x7 0#12)) :=
      (CodeAt.fetch_at hcode 10 0x00038067#32 (by rfl) mid (by rfl)).trans (by rfl)
    have hstep : ordinaryStep mid (.base (.JALR .x0 .x7 0#12)) = some (mid.setPC (mid.getReg .x7 &&& ~~~1#64)) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
    let t := mid.setPC (mid.getReg .x7 &&& ~~~1#64)
    have hret : Steps image mid 1 1 t := Steps.step hfetch hstep (Steps.refl _)
    have hpr : RegsPreserved [.x10,.x11,.x12] s mid := by
      intro reg hn
      by_cases e : reg=.x21
      · subst reg; change (r.st.regs.get Reg.x21).eval s = _; rw [E.beq_eq h21]; exact hs21.symm
      by_cases e' : reg=.x22
      · subst reg; change (r.st.regs.get Reg.x22).eval s = _; rw [E.beq_eq h22]; exact hs22.symm
      exact SymState.regsPreserved hpres s _ reg (by simpa [e,e'] using hn)
    have h7 := hpr .x7 (by decide)
    refine ⟨t,_,_,hrel.trans hret,by omega,by omega,?_,?_,?_,?_⟩
    · change (mid.getReg .x7 &&& ~~~1#64) = _; rw [h7]
    · change (r.st.regs.get Reg.x10).eval s = _; rw [E.beq_eq h10]; rfl
    · exact fun reg hn => (MachineState.getReg_setPC).trans (hpr reg hn)
    · intro a; change memEval s r.st.mem a = _; rw [hmem]; rfl


/-- The binomial-coefficient subroutine, proved for every permitted (n,k). -/
theorem choose_spec {image : Image} {pc : Word} (hcode : CodeAt image pc chooseCode)
    (s : MachineState) (hpc : s.pc = pc) (n k : Nat)
    (hn : n < 105) (hk0 : 0 < k) (hk5 : k ≤ 5)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 n) (hs22 : s.getReg .x22 = BitVec.ofNat 64 k) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps image s steps cycles t ∧
      steps ≤ 31 ∧ cycles ≤ 61 ∧ t.pc = (s.getReg .x7 &&& ~~~1#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (n.choose k) ∧
      RegsPreserved [.x10,.x11,.x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := allChecked ⟨n,hn⟩ ⟨k-1,by omega⟩
  simp only [show k-1+1=k by omega] at h
  exact spec_of_checked hcode s hpc n k hs21 hs22 h

set_option maxRecDepth 8000 in
theorem signCodeAt : CodeAt Images.signImage 0x1aa8#64 chooseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem verifyCodeAt : CodeAt Images.verifyImage 0x194c#64 chooseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

end ShrincsGolfCandidate.Wct5.Machine.GridChoose
