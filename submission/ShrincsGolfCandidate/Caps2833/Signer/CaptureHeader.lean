import ShrincsGolfCandidate.Caps2833.Signer.CapturePath
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitDispatch
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitDispatch

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev withSeed (s : MachineState) := b2490 (setup s)

private theorem before (s : MachineState) (p:s.pc=0x2454#64) (ss:s.getReg .x2=sp)
    (last:s.getReg .x31=sp+480#64) (ch:Fin 23) (chAt:s.getReg .x30=.ofNat 64 ch.val)
    (step:s.getReg .x15=1680#64) (selected:s.getReg .x19=0xffffffffffffffff#64) :
    Steps signImage s 15 18 (setup s) ∧ (setup s).pc=0x2490#64 ∧ (setup s).getReg .x24=tap ch 0 := by
  let a:=b2454 s
  let b:=b2464 a
  have as':a.getReg .x2=sp:=ss
  have al:a.getReg .x31=sp+480#64:=last
  have pre:=b2454_steps s p (by trivial)
  have st:=b2464_steps a rfl (by simp [Result.obligs,b2464Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,as',al,sp] <;> decide)
  have ptr:=selected_pointer s ch.val chAt step selected
  have ne:tap ch 0≠0#64:=by
    intro eq;have h:=congrArg BitVec.toNat eq;have hi:=ch.isLt
    simp only [tap,BitVec.toNat_ofNat] at h;omega
  refine ⟨(pre.trans st).trans (b248c_steps b rfl (by trivial)),?_,ptr⟩
  change (if (b2454 s).getReg .x24==0#64 then _ else _)=_
  rw [ptr,beq_eq_false_iff_ne.mpr ne];rfl

theorem header (s : MachineState) (p:s.pc=0x2454#64) (ss:s.getReg .x2=sp)
    (last:s.getReg .x31=sp+480#64) (ch:Fin 23) (chAt:s.getReg .x30=.ofNat 64 ch.val)
    (step:s.getReg .x15=1680#64) (selected:s.getReg .x19=0xffffffffffffffff#64)
    (div:s.getReg .x21=36079#64) (res:s.getReg .x7=22193#64) (stride:s.getReg .x22=0x100000000#64) :
    Steps signImage s 18 21 (withSeed s) ∧ (withSeed s).pc=0x249c#64 ∧
    SavingFrame (withSeed s) (s.getReg .x14) ∧ (withSeed s).getMem source=queryHeader s ∧
    (withSeed s).getReg .x24=tap ch 0 ∧ atNode (withSeed s) ch 0=(s.getReg .x10,s.getReg .x12,s.getReg .x11) := by
  obtain ⟨pre,pos,ptr⟩:=before s p ss last ch chAt step selected
  obtain ⟨run,nxt,node,frame,regs⟩:=seed_write (setup s) pos ch ch.isLt ptr
  obtain ⟨hh,ht,h4,h5,h7⟩:=setup_mem s ss last
  have g:=tap_span ch 0 ch.isLt (by decide)
  have high (x : Word) (range:sp.toNat≤x.toNat) : (withSeed s).getMem x=(setup s).getMem x := by
    have low0:(tap ch 0).toNat<sp.toNat:=by simpa using (g 0).2
    have low1:(tap ch 0+8).toNat<sp.toNat:=(g 1).2
    have low2:(tap ch 0+16).toNat<sp.toNat:=(g 2).2
    apply frame x <;> intro eq <;> rw [eq] at range <;> omega
  have nz:tap ch 0≠0#64:=by
    intro eq;have v:=congrArg BitVec.toNat eq;have sm:=ch.isLt
    simp only [tap,BitVec.toNat_ofNat] at v;omega
  have t:(withSeed s).getReg .x24=tap ch 0:=(regs _).trans ptr
  refine ⟨pre.trans run,nxt,⟨(regs _).trans ss,(regs _).trans div,(regs _).trans res,(regs _).trans stride,
    fun eq=>nz (t.symm.trans eq),(high _ (by decide)).trans ht,(high _ (by decide)).trans h4,(high _ (by decide)).trans h5,
    (high _ (by decide)).trans h7⟩,(high _ (by decide)).trans hh,t,node⟩
#check header
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
