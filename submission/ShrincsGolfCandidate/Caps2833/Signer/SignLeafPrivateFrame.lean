import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitStore

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- Only the accumulator and SHA temporaries are overwritten by the complete private-mode digit. -/
def registerChanges : List Reg := [.x5,.x10,.x11,.x12,.x24,.x25,.x26,.x27]

theorem readyReg (s:MachineState) (r:Reg) (h:r ∉ registerChanges) : (ready s).getReg r=s.getReg r := by
  have q2410 (u:MachineState) : (b2410 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2410Sym.res.st) (by decide +kernel) u _ r h
  have q2428 (u:MachineState) : (b2428 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2428Sym.res.st) (by decide +kernel) u _ r h
  have q243c (u:MachineState) : (b243c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b243cSym.res.st) (by decide +kernel) u _ r h
  have q2450 (u:MachineState) : (b2450 u).getReg r=u.getReg r:=
    (setPC_regsPreserved registerChanges _ _ r h).trans (setReg_regsPreserved (clob:=registerChanges) (rd:=.x25) (by decide) u _ r h)
  have q2454 (u:MachineState) : (b2454 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2454Sym.res.st) (by decide +kernel) u _ r h
  have q2464 (u:MachineState) : (b2464 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2464Sym.res.st) (by decide +kernel) u _ r h
  have q248c (u:MachineState) : (b248c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b248cSym.res.st) (by decide +kernel) u _ r h
  have q249c (u:MachineState) : (b249c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b249cSym.res.st) (by decide +kernel) u _ r h
  have q24a0 (u:MachineState) : (b24a0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b24a0Sym.res.st) (by decide +kernel) u _ r h
  exact (q24a0 _).trans ((q249c _).trans ((q248c _).trans ((q2464 _).trans ((q2454 _).trans ((q2450 _).trans ((q243c _).trans ((q2428 _).trans (q2410 s))))))))

private theorem memory (s:MachineState) (ss:s.getReg .x2=Chain.sp) (last:s.getReg .x31=Chain.sp+480#64)
    (x:Word) (hx:Outside x) : (b2464 s).getMem x=s.getMem x := by
  change memEval s b2464Sym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  simp only [b2464Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Addr.eval,E.eval,ss,last];rintro rfl;exact absurd hx (by unfold Outside;decide)

theorem readyMem (s:MachineState) (ss:s.getReg .x2=Chain.sp) (last:s.getReg .x31=Chain.sp+480#64)
    (x:Word) (out:Outside x) : (ready s).getMem x=s.getMem x := by
  let t:=b2454 (SeedLoad.finish s)
  change (b2464 t).getMem x=s.getMem x
  exact memory t ss last x out

theorem saved_regs (s:MachineState) (r:Reg) (nr:r∉.x30::registerChanges) :
    (DigitStore.saved s).getReg r=s.getReg r := by
  have a (u:MachineState) : (b23c0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b23c0Sym.res.st) (by decide +kernel) u _ r nr
  have b (u:MachineState) : (b23f0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b23f0Sym.res.st) (by decide +kernel) u _ r nr
  exact (b _).trans (a s)

theorem unchanged (s:MachineState) (l lf tree ch:Nat) (w:Work s l lf tree ch) {t : MachineState}
    (regs:RegsPreserved clobbered (ready s) t) (mem:∀a, Outside a→t.getMem a=(ready s).getMem a) :
    (∀r,r∉registerChanges→t.getReg r=s.getReg r) ∧ (∀a,Outside a→t.getMem a=s.getMem a) := by
  refine ⟨?_,fun a out=>(mem a out).trans (readyMem s w.stack w.last a out)⟩
  intro r nr
  have nc:r∉clobbered:=by intro inside;apply nr;cases r <;>first|decide|exact False.elim (by simpa [clobbered] using inside)
  exact (regs r nc).trans (readyReg s r nr)

#check unchanged
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
