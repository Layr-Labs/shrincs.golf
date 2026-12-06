import ShrincsGolfCandidate.Caps2833.Forest.GuardFillRequest

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev slot (j : Nat) : Word := .ofNat 64 (0x160000+32*j)

theorem valid_slots (j : Fin 258) :
    ∀ k : Fin 4, accessValid (slot j+BitVec.ofNat 64 (8*k.val)) 8=true ∧
      (∀ m : Fin 5, slot j+BitVec.ofNat 64 (8*k.val) ≠ dst+BitVec.ofNat 64 (8*m.val)) := by
  intro k
  have jh:=j.isLt;have kh:=k.isLt
  have val : (slot j+BitVec.ofNat 64 (8*k.val)).toNat = 0x160000+32*j.val+8*k.val := by
    simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  constructor
  · simp [accessValid,rangeValid,val,MEMORY_BYTES];omega
  · intro m eq
    have nat:=congrArg BitVec.toNat eq
    rw [val] at nat
    have mval : (dst+BitVec.ofNat 64 (8*m.val)).toNat=0xdffde8+8*m.val := by fin_cases m <;> decide
    rw [mval] at nat
    have mh:=m.isLt
    omega

theorem step12 (s : MachineState) (p : s.pc=0x110c) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x14=slot j) : Steps signImage s 12 12 (b110c s) := by
  apply b110c_steps s p
  simp only [Result.obligs,b110cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x14=slot j) :
    (∀ k : Fin 4,(b110c s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b110c s).getMem src=s.getMem src+s.getReg .x23 ∧
    (b110c s).getReg .x14=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b110c s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+40#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+40#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+40#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+40#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b110c,b110cSym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b110c,b110cSym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x14+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b110c,b110cSym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
