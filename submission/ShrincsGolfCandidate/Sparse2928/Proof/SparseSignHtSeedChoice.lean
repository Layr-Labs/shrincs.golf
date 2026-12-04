import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtWalkState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignTreeEntry
namespace ShrincsGolfCandidate.Sparse2928.SignHtSeedChoice
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 780000
set_option maxRecDepth 15000
def loc (d:Nat) : Word:=W (0xffdf18+4*d)
shrincs_block off := pathRun {} Images.signImage 0x2484 2 0x2468 (pin SymState.init .x21 0)
shrincs_block onCase := pathRun {} Images.signImage 0x247c 5 0x2468 (pin (pin SymState.init .x2 sp) .x21 1)
shrincs_block ld0 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 0))
shrincs_block ld1 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 1))
shrincs_block ld2 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 2))
shrincs_block ld3 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 3))
shrincs_block ld4 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 4))
shrincs_block ld5 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 5))
shrincs_block ld6 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 6))
shrincs_block ld7 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 7))
shrincs_block ld8 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 8))
shrincs_block ld9 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 9))
shrincs_block ld10 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 10))
shrincs_block ld11 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 11))
shrincs_block ld12 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 12))
shrincs_block ld13 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 13))
shrincs_block ld14 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 14))
shrincs_block ld15 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 15))
shrincs_block ld16 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 16))
shrincs_block ld17 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 17))
shrincs_block ld18 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 18))
shrincs_block ld19 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 19))
shrincs_block ld20 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 20))
shrincs_block ld21 := pathRun {} Images.signImage 0x2484 2 0x247c (pin SymState.init .x10 (loc 21))
def read (d : Fin 22) : Result := match d.val with
  | 0 => ld0.res
  | 1 => ld1.res
  | 2 => ld2.res
  | 3 => ld3.res
  | 4 => ld4.res
  | 5 => ld5.res
  | 6 => ld6.res
  | 7 => ld7.res
  | 8 => ld8.res
  | 9 => ld9.res
  | 10 => ld10.res
  | 11 => ld11.res
  | 12 => ld12.res
  | 13 => ld13.res
  | 14 => ld14.res
  | 15 => ld15.res
  | 16 => ld16.res
  | 17 => ld17.res
  | 18 => ld18.res
  | 19 => ld19.res
  | 20 => ld20.res
  | _ => ld21.res
theorem atDigit (d:Fin 22) : (W d.val <<< (2:Nat))+0xffdf18=loc d.val := by revert d;decide +kernel
theorem read_steps (d:Fin 22) (s:MachineState) (pc:s.pc=0x247c) (ptr:s.getReg .x10=loc d.val) :
    Steps Images.signImage s 2 2 ((read d).toState s) := by
  fin_cases d
  · exact path_steps ld0 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld1 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld2 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld3 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld4 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld5 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld6 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld7 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld8 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld9 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld10 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld11 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld12 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld13 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld14 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld15 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld16 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld17 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld18 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld19 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld20 trivial (pin_entry (init_entry s pc) ptr)
  · exact path_steps ld21 trivial (pin_entry (init_entry s pc) ptr)
theorem put (d:Fin 22) (s:MachineState) :
    ((read d).toState s).getReg .x13=BinOp.eval (.w .sub) (s.getReg .x23) ((s.getWord32 (loc d.val)).signExtend 64) := by fin_cases d <;> rfl

theorem countdown (len rem : Fin 71) (ok:rem.val≤len.val) :
    BinOp.eval (.w .sub) (W len.val) (((W rem.val).truncate 32).signExtend 64)=clock (len.val-rem.val+1) 0 := by
  revert len rem;decide +kernel

structure Output (s t:MachineState) (mark:Nat):Prop where
  pc:t.pc=0x2484
  count:t.getReg .x13=clock mark 0
  regs (r:Reg) : r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → t.getReg r=s.getReg r
  mem:t.mem=s.mem

theorem choose (s:MachineState) (d:Fin 22) (len rem:Fin 71) (hit:Bool) (ok:rem.val≤len.val)
    (pc:s.pc=0x2468) (stack:s.getReg .x2=sp) (chosen:s.getReg .x21=if hit then 1 else 0)
    (idx:s.getReg .x20=W d.val) (length:s.getReg .x23=W len.val)
    (ptr:s.getMem 0xff79f8=0xffdf18) (data:s.getWord32 (loc d.val)=(W rem.val).truncate 32) :
    ∃ t k,Steps Images.signImage s k k t ∧ k≤7 ∧ Output s t (if hit then len.val-rem.val+1 else 0) := by
  cases hit
  case false =>
    have go:=path_steps off trivial (pin_entry (init_entry s pc) chosen)
    refine ⟨_,2,go,by decide,rfl,rfl,?_,rfl⟩
    intro r a b c;cases r <;> first | rfl | exact chosen.symm | contradiction
  case true =>
    let t:=onCase.res.toState s
    have go:=path_steps onCase trivial (pin_entry (pin_entry (init_entry s pc) stack) chosen)
    have location:t.getReg .x10=loc d.val:=by
      change s.getMem 0xff79f8+(s.getReg .x20 <<< 2)=_
      rw [idx,ptr,BitVec.add_comm];exact atDigit d
    let u:=(read d).toState t
    have rd:=read_steps d t rfl location
    have pub : u.getReg .x13=clock (len.val-rem.val+1) 0 :=by
      rw [put];change BinOp.eval (.w .sub) (s.getReg .x23) ((s.getWord32 (loc d.val)).signExtend 64)=_
      rw [length,data];exact countdown len rem ok
    refine ⟨u,7,go.trans rd,by decide,?_,pub,?_,?_⟩
    · fin_cases d <;> rfl
    · intro r a b c
      have same:u.getReg r=t.getReg r:=by fin_cases d <;> cases r <;> first | rfl | contradiction
      apply same.trans;cases r <;> first | rfl | exact stack.symm | exact chosen.symm | contradiction
    · fin_cases d <;> rfl
end ShrincsGolfCandidate.Sparse2928.SignHtSeedChoice
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtSeedChoice.choose
