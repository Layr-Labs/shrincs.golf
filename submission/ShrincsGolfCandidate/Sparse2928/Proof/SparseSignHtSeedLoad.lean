import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtWalkState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignTreeEntry
namespace ShrincsGolfCandidate.Sparse2928.SignHtSeedLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def layout:=pin (pin (pin SymState.init .x2 sp) .x24 (BitVec.ofNat 64 src)) .x25 0xffdcb8
shrincs_block setup:=pathRun {} Images.signImage 0x24a8 17 0x2464 layout
shrincs_block test:=symRunAux {} (Images.signCode.drop 1322) 0x24a8 1 SymState.init
private theorem highBit (a : BitVec 256) :
    LoadKind.bu.fromWord (a.extractLsb' 128 64) 0 &&& 1=topBit64 (loNode129 a).2.2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [LoadKind.fromWord,extractByte,loNode129,topBit64,BitVec.toNat_and,
    BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.extractLsb'_toNat]
  simp [BitVec.truncate,BitVec.zeroExtend,Nat.and_one_is_mod];omega

def index (layer : Fin 4) (j : Fin 22) : Fin 180 := ⟨SignTreeEntry.cursor layer+j.val, by revert layer j;decide +kernel⟩
theorem scaled (layer:Fin 4) (j:Fin 22) :
    SignTreeEntry.savedSlots layer+((W j.val <<< (5:Nat))-(W j.val <<< (3:Nat)))=lane (index layer j) 0 := by revert layer j;decide +kernel
theorem stride (j:Fin 22) : (W j.val <<< (5:Nat))-(W j.val <<< (3:Nat))=W (24*j.val) :=by revert j;decide +kernel

structure Input (s:MachineState) (layer:Fin 4) (leaf:Nat) (j:Fin 22) (len mark:Nat) (tree:Word) (a:BitVec 256) : Prop where
  pc:s.pc=0x2464
  stack:s.getReg .x2=sp
  buf:s.getReg .x24=BitVec.ofNat 64 src
  pad:s.getReg .x25=0xffdcb8
  regOne:s.getReg .x8=1
  digit:s.getReg .x20=W j.val
  count:s.getReg .x23=W len
  watch:s.getReg .x13=clock mark 0
  head:s.getReg .x18=VerifyUpperChain.base layer.val leaf j.val 0
  adr:s.getReg .x19=tree
  save:s.getMem 0xff7a50=SignTreeEntry.savedSlots layer
  mask:s.getMem 0xff7a00=(-1)
  lo:s.getMem 0xffde58=a.extractLsb' 0 64
  hi:s.getMem 0xffde60=a.extractLsb' 64 64
  top:s.getMem 0xffde68=a.extractLsb' 128 64

def kept (r:Reg):Bool := !([Reg.x10,.x11,.x12,.x14,.x15,.x16].contains r)
structure Output (s t:MachineState) (layer:Fin 4) (leaf:Nat) (j:Fin 22) (len mark:Nat) (tree:Word) (a:BitVec 256):Prop where
  pc:t.pc=0x24ac
  state:State t (index layer j) layer.val leaf j.val 0 len mark tree (loNode129 a)
  offset:t.getReg .x14=W (24*j.val)
  regs (r:Reg):kept r=true→t.getReg r=s.getReg r
  mem (x:Word):(x.toNat<src ∨ src+64≤x.toNat)→ t.getMem x=s.getMem x

theorem run (s:MachineState) (layer:Fin 4) (leaf:Nat) (j:Fin 22) (len mark:Nat) (tree:Word) (a:BitVec 256)
    (h:Input s layer leaf j len mark tree a) :
    ∃ t,Steps Images.signImage s 18 18 t ∧ Output s t layer leaf j len mark tree a := by
  let u:=setup.res.toState s
  have first:=path_steps setup (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.buf) h.pad)
  have tr:=block_steps test (codeAt_drop Images.signImage 0x24a8 1322 rfl (by decide)) trivial (init_entry u (by rfl))
  have target:u.getReg .x15=lane (index layer j) 0:=by
    change s.getMem 0xff7a00 &&& (s.getMem 0xff7a50+((s.getReg .x20 <<< 5)-(s.getReg .x20 <<< 3)))=_
    rw [h.mask,h.save,h.digit,scaled];exact BitVec.allOnes_and
  let t:=test.res.toState u
  have pc:t.pc=0x24ac:=by
    change (if u.getReg .x15==0 then (0x24bc:Word) else 0x24ac)=_
    rw [target,beq_eq_false_iff_ne.mpr (lane_nonzero _)];rfl
  refine ⟨t,first.trans tr,pc,⟨⟨rfl,rfl,h.regOne,h.head,h.lo,h.hi,?_,h.adr,rfl,rfl,rfl,rfl⟩,target,h.count,h.watch⟩,?_,?_,?_⟩
  · change LoadKind.bu.fromWord (s.getMem 0xffde68) 0 &&& 1=_
    rw [h.top,highBit]
  · change (s.getReg .x20 <<< 5)-(s.getReg .x20 <<< 3)=_
    rw [h.digit,stride]
  · intro r ok;cases r <;> first | rfl | exact h.stack.symm | exact h.buf.symm | exact h.pad.symm | cases (show false=true from ok)
  · exact fun a ha=>result_frame_outside_constants setup.res s src (src+64) a ha (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.SignHtSeedLoad
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtSeedLoad.run
