import ShrincsGolfCandidate.Caps2833.WirePackGroupsArg4Digit

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local irreducible] suffix
theorem tail_step (i : Fin 7) (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (bounds : GoodSp sp)
    (top : Nat) (s : MachineState) (p : s.pc=finishPC (prevId i)) (bank : Bank (sp+32) top (suffix r m 4 (36-i.val)) s)
    (size : sizeValue (prevId i) s=W top) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    ∃ t k c newTop,Steps signImage s k c t ∧ c≤236 ∧ t.pc=finishPC (nextId i) ∧ Bank (sp+32) newTop (suffix r m 4 (35-i.val)) t ∧
     (i.val<6 → sizeValue (nextId i) t=W newTop) ∧ (i.val=6 → t.getReg .x21=29#64) ∧
     RegsPreserved tailChanges s t ∧ MemEqOutside (stackFrame (sp+32)) s t := by
  obtain ⟨floor,room,align⟩:=bounds
  have B := bounds_at valid 4 (35-i.val) (by change _<38;omega)
  have eql := suffix_next r m 4 (35-i.val) (by change _<38;omega)
  rw [show 35-i.val+1=36-i.val by have:=i.isLt;omega] at eql
  obtain ⟨V,Q,R,E⟩:=arg_values i r m valid sp s f src
  obtain ⟨a,k,A,price,call,ra,ma⟩:=all_setups i (sp+32) top _ _ s (by omega) bank.cap p f.stack size V Q R E
  obtain ⟨t,n,c,T,cost,pc,bank',ret,rt,mt⟩:=invoke (nextId i) (sp+32) top _ _ _ a (by omega) (by omega) (by omega)
    (bank_mem bank ma) B.2.1 B.2.2 (eql ▸ suffix_small valid 4 (35-i.val) (by change _≤38;omega)) call
    ((ra _ (by decide)).trans f.stack) ((ra _ (by decide)).trans f.bank)
  rw [eql] at bank'
  refine ⟨t,k+n,k+c,_,A.trans T,by omega,pc,bank',fun h=>ret.received (by change i.val+1<7;omega),
    fun h=>ret.last (by change i.val+1=7;omega),ra.trans rt (by decide) ?_,fun q h=>(mt q h).trans (ma q)⟩
  fin_cases i <;> decide
#print axioms tail_step
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
