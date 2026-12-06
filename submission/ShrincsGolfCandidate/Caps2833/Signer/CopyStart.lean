import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple
import ShrincsGolfCandidate.Caps2833.Signer.SignParamMemory

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev countBase (r:Bool) (k:Fin 4) := ((List.range k.val).map fun i=>(params r i).len).sum
abbrev firstIndex (r:Bool) (k:Fin 4) : Word := address (LLBASE_offset+4*layer r k)
abbrev lengthIndex (r:Bool) (k:Fin 4) : Word := address (LL_offset+4*layer r k)
abbrev copySp := 0xdffe70#64

structure Setup (s:MachineState) (r:Bool) (k:Fin 4) : Prop where
  stack : s.getReg .x2=copySp
  route : s.getMem copySp=if r then 16#64 else 0#64
  layer : s.getReg .x21=.ofNat 64 (4*k.val)

private theorem addZero (x:Word) : x+signExtend12 0#12=x := by
  rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]

private theorem index_spans (r:Bool) (k:Fin 4) :
    accessValid (lengthIndex r k) 4=true ∧ accessValid (firstIndex r k) 4=true :=by
  cases r <;>fin_cases k <;>decide +kernel

theorem sizes (r:Bool) (k:Fin 4) :
   0<(params r k.val).len ∧ (params r k.val).len≤23 ∧ countBase r k+(params r k.val).len≤86 := by
  cases r <;>fin_cases k <;>decide +kernel

theorem len_word (s:MachineState) (r:Bool) (k:Fin 4) (rom:rodata s) :
   ((s.getWord32 (lengthIndex r k)).zeroExtend 64)=BitVec.ofNat 64 (params r k.val).len := by
  apply BitVec.eq_of_toNat_eq
  have q:=(layout_loaded rom r k).1
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,q,lengthIndex]

theorem base_word (s:MachineState) (r:Bool) (k:Fin 4) (rom:rodata s) :
   ((s.getWord32 (firstIndex r k)).signExtend 64)=BitVec.ofNat 64 (countBase r k) := by
  have q: (s.getWord32 (firstIndex r k)).toNat=countBase r k := (layout_loaded rom r k).2.2.2.2.2.1
  have value:s.getWord32 (firstIndex r k)=BitVec.ofNat 32 (countBase r k):=by
    apply BitVec.eq_of_toNat_eq
    rw [q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have z:=(sizes r k).2.2;omega)]
  rw [value]
  cases r <;>fin_cases k <;>decide +kernel

theorem len_prefix (s:MachineState) (pc:s.pc=0x1d00#64) (r:Bool) (k:Fin 4)
    (a:Setup s r k) :
    Steps signImage s 5 5 (b1d00 s) ∧ (b1d00 s).getReg .x10=lengthIndex r k := by
  refine ⟨b1d00_steps s pc ?_,?_⟩
  · simp [Result.obligs,b1d00Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,copySp] <;> decide
  · simp only [b1d00,b1d00Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,a.stack,a.layer,BitVec.add_zero,a.route]
    cases r <;>fin_cases k <;>decide +kernel

abbrev afterLength (s:MachineState) := b1d18 (b1d14 (b1d00 s))

theorem base_prefix (s:MachineState) (pc:s.pc=0x1d20#64) (r:Bool) (k:Fin 4)
    (a:Setup s r k) :
    Steps signImage s 5 5 (b1d20 s) ∧ (b1d20 s).getReg .x10=firstIndex r k :=by
  refine ⟨b1d20_steps s pc ?_,?_⟩
  · simp [Result.obligs,b1d20Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,copySp] <;>decide
  · simp only [b1d20,b1d20Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,a.stack,a.layer,BitVec.add_zero,a.route]
    cases r <;>fin_cases k <;>decide +kernel

#check len_prefix
#check base_prefix
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
