import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerSweep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtClear
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
abbrev startState:=pin (pin SymState.init .x2 sp) .x23 0xffdf98
shrincs_block head:=pathRun {} Images.signImage 0x2f0c 14 0x19b4 startState
shrincs_block back:=pathRun {} Images.signImage 0x19dc 4 0x2f1c (pin (pin SymState.init .x1 0x19d4) .x2 sp)
shrincs_block suffix:=pathRun {} Images.signImage 0x1a24 19 0x19e0 (pin SymState.init .x2 sp)
def load (s:MachineState):=(s.setReg .x19 ((s.getWord32 (s.getReg .x10)).zeroExtend 64)).setPC (s.pc+4)
theorem load_step (s:MachineState) (pc:s.pc=0x19dc) (valid:accessValid (s.getReg .x10) 4=true):Steps Images.signImage s 1 1 (load s):=by
  have f:fetch Images.signImage s=some (.base (.LWU .x19 .x10 0)):=by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  have ok:memoryArgumentsValid s (.LWU .x19 .x10 0)=true:=by change accessValid (s.getReg .x10+0) 4=true;simpa using valid
  change (if memoryArgumentsValid s _ then _ else _)=_;rw [ok]
  exact congrArg (fun a:Word=>some ((s.setReg .x19 ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)
def ownerPtr (row:Fin 11):Word:=W (0xffdf98+12+4*row.val)
def held (r:Reg):= [Reg.x2,.x8,.x18,.x20,.x21,.x22,.x24,.x25,.x27].contains r
def protect (a:Word):=(a.toNat<0xffaa88 ∨ 0xffaad0≤a.toNat) ∧ (a.toNat<0xffab18 ∨ 0xffac98≤a.toNat)
def address (pos who:Word):=pos+(who <<< (48:Nat))
theorem addressNat (pos:Nat) (who:Fin 256):address (W pos) (W who.val)=W (pos+2^48*who.val):=by
  have mul:(W who.val <<< (48:Nat))=W (2^48*who.val):=by revert who;decide +kernel
  rw [address,mul,←BitVec.ofNat_add]
private theorem shortByte (pos a:Word) (j:Fin 6):((pos >>> (8*j.val)).truncate 8) = ((address pos a >>> (8*j.val)).truncate 8):=by
  fin_cases j <;> apply BitVec.eq_of_toNat_eq <;> simp only [address,BitVec.truncate,BitVec.toNat_setWidth,
    BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq] <;> omega
def bytes (s:MachineState) (a:Word):Prop:=∀ n:Fin 8,(s.getMem (W (0xffaac8-8*n.val))).truncate 8=(a >>> (n.val*8)).truncate 8
private theorem firstOctet (pos who:Word):pos.truncate 8=(address pos who).truncate 8:=by
  apply BitVec.eq_of_toNat_eq;simp only [address,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega
private theorem word0 (s:MachineState):(suffix.res.toState s).getMem 0xffaac8=s.getReg .x26:=rfl
private theorem word1 (s:MachineState):(suffix.res.toState s).getMem 0xffaac0=(s.getReg .x26 >>> (8:Nat)):=rfl
private theorem word2 (s:MachineState):(suffix.res.toState s).getMem 0xffaab8=(s.getReg .x26 >>> (16:Nat)):=rfl
private theorem word3 (s:MachineState):(suffix.res.toState s).getMem 0xffaab0=(s.getReg .x26 >>> (24:Nat)):=rfl
private theorem word4 (s:MachineState):(suffix.res.toState s).getMem 0xffaaa8=(s.getReg .x26 >>> (32:Nat)):=rfl
private theorem word5 (s:MachineState):(suffix.res.toState s).getMem 0xffaaa0=(s.getReg .x26 >>> (40:Nat)):=rfl
private theorem word6 (s:MachineState):(suffix.res.toState s).getMem 0xffaa98=(s.getReg .x9 >>> (48:Nat)):=rfl
private theorem word7 (s:MachineState):(suffix.res.toState s).getMem 0xffaa90=(s.getReg .x9 >>> (56:Nat)):=rfl
private theorem written (s:MachineState) (pos who:Word) (posReg:s.getReg .x26=pos) (addrReg:s.getReg .x9=address pos who):
    bytes (suffix.res.toState s) (address pos who):=by
  intro n;fin_cases n
  · change ((suffix.res.toState s).getMem 0xffaac8).truncate 8=(address pos who >>> (0:Nat)).truncate 8
    rw [word0,posReg,BitVec.ushiftRight_zero];exact firstOctet pos who
  · change ((suffix.res.toState s).getMem 0xffaac0).truncate 8=(address pos who >>> (8:Nat)).truncate 8
    rw [word1,posReg];exact shortByte pos who 1
  · change ((suffix.res.toState s).getMem 0xffaab8).truncate 8=(address pos who >>> (16:Nat)).truncate 8
    rw [word2,posReg];exact shortByte pos who 2
  · change ((suffix.res.toState s).getMem 0xffaab0).truncate 8=(address pos who >>> (24:Nat)).truncate 8
    rw [word3,posReg];exact shortByte pos who 3
  · change ((suffix.res.toState s).getMem 0xffaaa8).truncate 8=(address pos who >>> (32:Nat)).truncate 8
    rw [word4,posReg];exact shortByte pos who 4
  · change ((suffix.res.toState s).getMem 0xffaaa0).truncate 8=(address pos who >>> (40:Nat)).truncate 8
    rw [word5,posReg];exact shortByte pos who 5
  · change ((suffix.res.toState s).getMem 0xffaa98).truncate 8=(address pos who >>> (48:Nat)).truncate 8
    rw [word6,addrReg]
  · change ((suffix.res.toState s).getMem 0xffaa90).truncate 8=(address pos who >>> (56:Nat)).truncate 8
    rw [word7,addrReg]
structure Out (s t:MachineState) (row:Fin 11) (who:Fin 256) (pos:Word) (chosen:BitVec 32):Prop where
  pc:t.pc=0x1a24
  idx:t.getReg .x23=0
  owner:t.getReg .x9=address pos (W who.val)
  chosen_:t.getReg .x19=chosen.zeroExtend 64
  key:bytes t (address pos (W who.val))
  bias:t.getMem 0xffaa88=W (16*who.val)
  regs (r):held r=true→t.getReg r=s.getReg r
  mem (a):protect a→t.getMem a=s.getMem a

theorem run (s:MachineState) (row:Fin 11) (who:Fin 256) (pos:Word) (chosen:BitVec 32)
    (pc:s.pc=0x19b4) (stack:s.getReg .x2=sp) (reader:s.getReg .x23=0xffdf98) (idx:s.getReg .x18=W who.val)
    (valPos:s.getMem 0xffdf98=pos) (loc:s.getMem 0xffaa10=ownerPtr row) (val:s.getWord32 (ownerPtr row)=chosen):
    ∃ t,Steps Images.signImage s 1568 1568 t ∧ Out s t row who pos chosen:=by
  let a:=head.res.toState s
  have pre:=path_steps head (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) stack) reader)
  have ra:a.getReg .x1=0x19d4:=rfl
  have address':a.getReg .x9=address pos (W who.val):=by change s.getMem 0xffdf98+(s.getReg .x18 <<< (48:Nat))=_;rw [valPos,idx];rfl
  have initial:SignHtClear.Byte 0xffab18 384 a 0:=⟨rfl,rfl,rfl⟩
  obtain ⟨b,bzero,f,last⟩:=SignHtClear.loop 0xffab18 384 (by decide) (by decide) a initial 384 (by decide)
  let c:=back.res.toState b
  have rkeep (r) (ok:r∉[Reg.x12,.x13,.x14]):=f.regs r ok
  have backSteps:=path_steps back (s:=b) trivial (pin_entry (pin_entry (init_entry b last.pc) ((rkeep _ (by decide)).trans ra)) (rkeep _ (by decide)))
  have loc':c.getReg .x10=ownerPtr row:=(f.mem 0xffaa10 (by decide)).trans loc
  have rd:=load_step c rfl (loc'.symm▸((by decide +kernel : ∀ r:Fin 11, accessValid (ownerPtr r) 4=true) row))
  have rr:c.getWord32 (ownerPtr row)=chosen:=by
    have eq:c.getMem (alignToDword (ownerPtr row))=s.getMem (alignToDword (ownerPtr row)):=f.mem _ ((by decide +kernel:∀ r:Fin 11,0xffab18+384≤(alignToDword (ownerPtr r)).toNat) row |> Or.inr)
    exact (congrArg (fun w=>extractWord32 w (byteOffset (ownerPtr row)/4)) eq).trans val
  let v:=load c
  have suf:=path_steps suffix (s:=v) trivial (pin_entry (init_entry v rfl) rfl)
  let t:=suffix.res.toState v
  have stored9:v.getReg .x9=address pos (W who.val):=(rkeep _ (by decide)).trans address'
  have stored26:v.getReg .x26=pos:=(rkeep .x26 (by decide)).trans valPos
  have old18:v.getReg .x18=W who.val:=(rkeep .x18 (by decide)).trans idx
  refine ⟨t,(((pre.trans bzero).trans backSteps).trans rd).trans suf,rfl,rfl,stored9,?_,?_,?_,?_,?_⟩
  · change (c.getWord32 (c.getReg .x10)).zeroExtend 64=_
    rw [loc',rr]
  · exact written v pos (W who.val) stored26 stored9
  · change v.getReg .x18 <<< (4:Nat)=_
    rw [old18];clear * - who;revert who;decide +kernel
  · intro r ok
    have f':t.getReg r=b.getReg r:=by cases r <;> first | cases (show false=true from ok) | exact (rkeep .x2 (by decide)).symm | rfl
    have g:a.getReg r=s.getReg r:=by cases r <;> first | cases (show false=true from ok) | exact stack.symm | rfl
    exact f'.trans ((rkeep r (by cases r <;> first | decide | cases (show false=true from ok))).trans g)
  · intro w safe
    exact (result_frame_outside_constants suffix.res v 0xffaa88 0xffaad0 w safe.1 (by decide +kernel)).trans (f.mem w safe.2)
end ShrincsGolfCandidate.Sparse2928.SignOwnerBegin
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerBegin.run
