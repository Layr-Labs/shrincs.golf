import ShrincsGolfCandidate.Caps2833.WireHighGroups
import ShrincsGolfCandidate.Caps2833.WireHighGroups

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
def tailValue (raw : Raw) (g : Fin 5) := leftover raw g (WireHigh.length g)
def widthAfter (raw : Raw) (g : Fin 5) := limbs (tailValue raw g)
def highCharge (raw : Raw) (g : Fin 5) := loadedCharge (count g) (groupNat raw g) (if g.val=4 then tail else groups)
def fitsGroup (raw : Raw) (g : Fin 5) := g.val=4 ∨ groupNat raw g<radix^36
instance (raw : Raw) (g : Fin 5) : Decidable (fitsGroup raw g) := inferInstanceAs (Decidable (_ ∨ _))

theorem traverse (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (s : MachineState)
    (old : Cursor p r raw g 0 (count g) s) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧
      c≤16*highCharge raw g+8*(count g-widthAfter raw g)+85*pairs g+4 ∧
      t.pc=(if fitsGroup raw g then 0x1fe8#64 else 0x228c#64) ∧
      Base p raw g t ∧ Prefix r raw t (36*g.val+WireHigh.length g) ∧
      t.getReg .x16=BitVec.ofNat 64 (widthAfter raw g) ∧
      t.getWord32 (WireBank.slot (p+40) 19)=BitVec.ofNat 32 (widthAfter raw g) ∧
      BankAt t (p+40) (count g) (tailValue raw g) ∧
      RegsPreserved changes s t ∧ MemEqOutside (writes p) s t := by
  obtain ⟨sched,live,bound⟩:=schedule g
  obtain ⟨u,f,n,c,su,cost,le,_,fin,state,ur,um⟩:=visit p r raw g (pairs g) 0 (count g) s old (by decide) (by simpa using live)
  have positive : 0<pairs g := by unfold pairs;split <;> decide
  have tailR : value raw g (0+2*pairs g)=tailValue raw g := by simp only [value,Nat.zero_add,Nat.min_eq_right bound,tailValue]
  have size : f=widthAfter raw g := (fin positive).trans (congrArg limbs tailR)
  have pc : u.pc=0x227c#64 := by rw [state.pc,if_neg (by omega)]
  have ok : accepts g f ↔ fitsGroup raw g := acceptance_value raw g f size
  obtain ⟨t,a,ut,cc,ep,tr,tm⟩:=dispatch u g ⟨f,by have:=count_max g;omega⟩ pc state.ctx.group state.width
  have H : RegsPreserved changes u t := fun k hk=>tr k (by cases k <;> first | decide | exact (hk (by decide)).elim)
  have endPc : t.pc=(if fitsGroup raw g then 0x1fe8#64 else 0x228c#64) := by
    change t.pc=(if accepts g f then _ else _) at ep
    by_cases h:fitsGroup raw g
    · rw [if_pos (ok.mpr h)] at ep;rw [if_pos h];exact ep
    · rw [if_neg (mt ok.mp h)] at ep;rw [if_neg h];exact ep
  have startValue : value raw g 0=groupNat raw g := by simp [value,leftover]
  rw [sched,startValue,size] at cost
  have P:=state.fields
  rw [Nat.zero_add,Nat.min_eq_right bound] at P
  have fr : MemEqOutside (writes p) u t := fun a _=>tm a
  refine ⟨_,_,_,su.trans ut,by unfold highCharge;omega,endPc,state.ctx.keep H fr,prefix_same tm P,?_,?_,?_,
    fun i hi=>(H i hi).trans (ur i hi),um.trans fr⟩
  · rw [←size];exact (tr _ (by decide)).trans state.width
  · rw [←size];exact (getWord32_congr _ _ tm _).trans state.header
  · intro j hj
    have V:=(getWord32_congr _ _ tm _).trans (state.bank j hj)
    rwa [tailR] at V
#print axioms traverse
end ShrincsGolfCandidate.Caps2833.WireHighCtx
