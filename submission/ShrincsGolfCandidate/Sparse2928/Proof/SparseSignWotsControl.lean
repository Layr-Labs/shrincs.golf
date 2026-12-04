import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsCall
namespace ShrincsGolfCandidate.Sparse2928.SignWotsControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
def flag (b:Bool):Word:=if b then 1 else 0
def readState (l : Fin 4) (b : Bool) :=pin (pin SymState.init .x18 (addr l)) .x10 (flag b)
def next (b:Bool):Word:=if b then 0x2a64 else 0x2a54
shrincs_block pick00 := pathRun {} Images.signImage (next false) 2 0x2a4c (readState 0 false)
shrincs_block pick01 := pathRun {} Images.signImage (next true) 2 0x2a4c (readState 0 true)
shrincs_block pick10 := pathRun {} Images.signImage (next false) 2 0x2a4c (readState 1 false)
shrincs_block pick11 := pathRun {} Images.signImage (next true) 2 0x2a4c (readState 1 true)
shrincs_block pick20 := pathRun {} Images.signImage (next false) 2 0x2a4c (readState 2 false)
shrincs_block pick21 := pathRun {} Images.signImage (next true) 2 0x2a4c (readState 2 true)
shrincs_block pick30 := pathRun {} Images.signImage (next false) 2 0x2a4c (readState 3 false)
shrincs_block pick31 := pathRun {} Images.signImage (next true) 2 0x2a4c (readState 3 true)

def extend (n : Nat) (hn:n<2^25) : (BitVec.ofNat 32 n).signExtend 64=W n := by
  have m:(BitVec.ofNat 32 n).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n<2^32)];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false m,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : n<2^32)]
theorem chosen (s : MachineState) (l : Fin 4) (n : Nat) (hit : Bool) (pc:s.pc=0x2a4c)
    (reg:s.getReg .x18=addr l) (rv:s.getReg .x10=flag hit) (c:ctr s l n) (bound:n<2^25) :
    ∃ t,Steps Images.signImage s 2 2 t ∧ t.pc=next hit ∧ t.getReg .x14=W n ∧
      t.getReg .x2=s.getReg .x2 ∧ SignWotsExit.Saved s t ∧ t.mem=s.mem := by
  have rd:= (congrArg (BitVec.signExtend 64) c).trans (extend n bound)
  fin_cases l <;> cases hit
  · refine ⟨_,path_steps pick00 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick01 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick10 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick11 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick20 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick21 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick30 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,path_steps pick31 (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) reg) rv),rfl,rd,rfl,?_,rfl⟩
    intro r hr;cases r <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))

def bumpState (l : Fin 4) :=pin (pin SymState.init .x18 (addr l)) .x27 (W (htCtrBits l))
shrincs_block inc0 := symRunAux {} (Images.signCode.drop 1685) 0x2a54 4 (bumpState 0)
shrincs_block inc1 := symRunAux {} (Images.signCode.drop 1685) 0x2a54 4 (bumpState 1)
shrincs_block inc2 := symRunAux {} (Images.signCode.drop 1685) 0x2a54 4 (bumpState 2)
shrincs_block inc3 := symRunAux {} (Images.signCode.drop 1685) 0x2a54 4 (bumpState 3)

def increment (s : MachineState) := SignDigestTail.inc (s.getReg .x14)
def resultPC (l : Fin 4) (x : Word) : Word := if (BinOp.eval (.w .srl) x (W (htCtrBits l))==0) then 0x2a18 else 0x2a64
def updated (s : MachineState) (l : Fin 4) (x : Word) := (s.setWord32 (addr l) (x.truncate 32)).mem
theorem bump (s : MachineState) (l : Fin 4) (pc:s.pc=0x2a54) (atCtr:s.getReg .x18=addr l)
    (bits:s.getReg .x27=W (htCtrBits l)) :
    ∃ t,Steps Images.signImage s 4 4 t ∧ t.pc=resultPC l (increment s) ∧ t.getReg .x14=increment s ∧
      t.getReg .x2=s.getReg .x2 ∧ SignWotsExit.Saved s t ∧ t.mem=updated s l (increment s) := by
  fin_cases l
  · let t:=inc0.res.toState s
    refine ⟨t,block_steps inc0 (codeAt_drop Images.signImage 0x2a54 1685 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) bits),rfl,rfl,rfl,?_,?_⟩
    · intro q h;cases q <;> first | rfl | exact atCtr.symm | exact bits.symm | exact False.elim (absurd h (by decide))
    · funext a
      change (if a=_ then _ else _)=_
      change (if a=_ then _ else _)=(if a==_ then _ else _)
      simp only [beq_iff_eq];rfl
  · let t:=inc1.res.toState s
    refine ⟨t,block_steps inc1 (codeAt_drop Images.signImage 0x2a54 1685 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) bits),rfl,rfl,rfl,?_,?_⟩
    · intro q h;cases q <;> first | rfl | exact atCtr.symm | exact bits.symm | exact False.elim (absurd h (by decide))
    · funext a
      change (if a=_ then _ else _)=_
      change (if a=_ then _ else _)=(if a==_ then _ else _)
      simp only [beq_iff_eq];rfl
  · let t:=inc2.res.toState s
    refine ⟨t,block_steps inc2 (codeAt_drop Images.signImage 0x2a54 1685 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) bits),rfl,rfl,rfl,?_,?_⟩
    · intro q h;cases q <;> first | rfl | exact atCtr.symm | exact bits.symm | exact False.elim (absurd h (by decide))
    · funext a
      change (if a=_ then _ else _)=_
      change (if a=_ then _ else _)=(if a==_ then _ else _)
      simp only [beq_iff_eq];rfl
  · let t:=inc3.res.toState s
    refine ⟨t,block_steps inc3 (codeAt_drop Images.signImage 0x2a54 1685 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) atCtr) bits),rfl,rfl,rfl,?_,?_⟩
    · intro q h;cases q <;> first | rfl | exact atCtr.symm | exact bits.symm | exact False.elim (absurd h (by decide))
    · funext a
      change (if a=_ then _ else _)=_
      change (if a=_ then _ else _)=(if a==_ then _ else _)
      simp only [beq_iff_eq];rfl

theorem cpu_cmp (l : Fin 4) (n : Nat) (small:n≤cap l) :
    resultPC l (W n)=if n<cap l then 0x2a18 else 0x2a64 := by
  have lim:=caps l
  by_cases h:n<cap l
  · have z:(W n).truncate 32=BitVec.ofNat 32 n:= by apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_ofNat]
    have mag : (BitVec.ofNat 32 n >>> htCtrBits l)=0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n<2^32),Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt h
    rw [if_pos h];fin_cases l
    · change ((if (((W n).truncate 32 >>> 23).signExtend 64==0) then (0x2a18:Word) else 0x2a64)=_)
      change (BitVec.ofNat 32 n >>> 23)=0 at mag
      rw [z,mag];rfl
    · change ((if (((W n).truncate 32 >>> 23).signExtend 64==0) then (0x2a18:Word) else 0x2a64)=_)
      change (BitVec.ofNat 32 n >>> 23)=0 at mag
      rw [z,mag];rfl
    · change ((if (((W n).truncate 32 >>> 23).signExtend 64==0) then (0x2a18:Word) else 0x2a64)=_)
      change (BitVec.ofNat 32 n >>> 23)=0 at mag
      rw [z,mag];rfl
    · change ((if (((W n).truncate 32 >>> 22).signExtend 64==0) then (0x2a18:Word) else 0x2a64)=_)
      change (BitVec.ofNat 32 n >>> 22)=0 at mag
      rw [z,mag];rfl
  · have e:n=cap l:=by omega
    subst n;clear h small lim;revert l;decide +kernel

end ShrincsGolfCandidate.Sparse2928.SignWotsControl
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsControl.bump
