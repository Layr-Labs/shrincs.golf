import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestOuterInput
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 600000
shrincs_block back := symRunAux {} (Images.verifyCode.drop 772) 0x1c10 7 pinned

def beforeHash (s : MachineState) := (code .outer).toState s
def round (s : MachineState) (j : Fin 6) (odd : Bool) (reply : BitVec 256) :=
  back.res.toState (writeHash (beforeHash (picked j s odd)) reply)

theorem back_steps (s : MachineState) (pc:s.pc=0x1c10) (st:s.getReg .x2=sp) :
    Steps Images.verifyImage s 7 7 (back.res.toState s) :=
  block_steps back (codeAt_drop Images.verifyImage 0x1c10 772 rfl (by decide)) trivial (pin_entry (init_entry s pc) st)

structure Stable (s : MachineState) : Prop where
  stride : s.getReg .x6=0x10000000
  stop : s.getReg .x16=ptr 6
  output : s.getReg .x19=result

def keepMem (a : Word) := 0xffe888≤a.toNat ∨ a.toNat<0xffe7e0

theorem memory (s : MachineState) (j : Fin 6) (odd : Bool) (reply : BitVec 256) :
    ∀ a : Word,keepMem a → (round s j odd reply).getMem a=s.getMem a := by
  intro a ok
  let p:=picked j s odd
  let h:=beforeHash p
  change (writeHash h reply).getMem a=_
  have od : h.getReg .x12=0xffe7e0 := rfl
  rw [writeHash_frame_outside h reply a _ od (by decide)]
  · have atPacket:=result_frame_outside_constants outer.res p src (src+64) a (by change 0xffe888≤a.toNat ∨ a.toNat<0xffe7e0 at ok;change a.toNat<0xffe848 ∨ 0xffe888≤a.toNat;omega) (by decide +kernel)
    have chooseMem : p.getMem a=s.getMem a := by cases odd <;> fin_cases j <;> rfl
    exact atPacket.trans chooseMem
  · change a.toNat<0xffe7e0 ∨ 0xffe7f8<a.toNat
    rcases ok with h|h <;> omega

theorem raised (s : MachineState) (j : Fin 6) (odd : Bool) (reply : BitVec 256) :
    let t:=round s j odd reply
    t.getReg .x11=reply.extractLsb' 0 64 ∧ t.getReg .x10=reply.extractLsb' 64 64 ∧ t.getReg .x12=0 := by
  let q:=beforeHash (picked j s odd)
  have od : q.getReg .x12=0xffe7e0 := rfl
  have lo : (writeHash q reply).getMem 0xffe7e0=reply.extractLsb' 0 64 := by rw [writeHash_words _ _ _ od];rfl
  have hi : (writeHash q reply).getMem 0xffe7e8=reply.extractLsb' 64 64 := by rw [writeHash_words _ _ _ od];rfl
  exact ⟨lo,hi,rfl⟩

theorem resumed_pc (s : MachineState) :
    (back.res.toState s).pc= if CmpOp.eq.eval (s.getReg .x14+24) (s.getReg .x16) then 0x1c64 else 0x1c2c := rfl

theorem nextRegs (s : MachineState) (j : Fin 6) (o : Bool) (a : BitVec 256) :
    let v:=writeHash (beforeHash (picked j s o)) a
    let t:=round s j o a
    v.getReg .x14=ptr j.val ∧ v.getReg .x16=s.getReg .x16 ∧
    t.getReg .x16=s.getReg .x16 ∧ t.getReg .x19=s.getReg .x19 ∧
    t.getReg .x6=s.getReg .x6 ∧ t.getReg .x2=sp ∧ t.getReg .x18=reader ∧
    t.getReg .x14=ptr (j.val+1) ∧ t.getReg .x13=BitVec.ofNat 64 (j.val+1) ∧
    t.getReg .x17=s.getReg .x17+s.getReg .x6 := by
  cases o <;> fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def nextPc (j : Fin 6) : Word := if j.val+1=6 then 0x1c64 else 0x1c2c
theorem afterPc (s : MachineState) (j : Fin 6) (o : Bool) (a : BitVec 256) (h:Stable s) :
    (round s j o a).pc=nextPc j := by
  obtain ⟨p,b,_⟩:=nextRegs s j o a
  change (back.res.toState _).pc=_
  rw [resumed_pc,p,b,h.stop]
  fin_cases j <;> rfl

def pairQ (j : Fin 6) (i : Fin 64) (addr : Word) (cur sib : Node129) : Query :=
  Frames.pairRequest 6 0 (index i j/2) j.val addr (first (parity i j) cur sib) (second (parity i j) cur sib)

theorem step (ans : Tape) (n : Nat) (j : Fin 6) (s : MachineState) (i : Fin 64)
    (addr : Word) (cur sib : Node129) (h : Head j s) (d : Values j s i addr cur sib) (st : Stable s) :
    let o:=parity i j
    let a:=ans n (pairQ j i addr cur sib)
    let t:=round s j o a
    ∃ k c, Trace Images.verifyImage ans n s k c 1 1 t ∧ k≤44 ∧ c≤173 ∧ t.pc=nextPc j ∧ Stable t ∧
      t.getReg .x14=ptr (j.val+1) ∧ t.getReg .x13=BitVec.ofNat 64 (j.val+1) ∧ t.getReg .x17=hd (j.val+1) := by
  intro o a t
  let p:=picked j s o
  obtain ⟨firstTr,pc,spRule,readerRule⟩:=ordering j s i h d.init
  have ixlt : index i j/2<64 :=by have H:=Nat.div_le_self i.val (2^j.val);have I:=i.isLt;unfold index;omega
  obtain ⟨use,after⟩:=query ans n .outer p 6 0 (index i j/2) j.val addr
    _ _ (components j s i addr cur sib d o) (by decide) (by decide) ixlt (by have :=j.isLt;omega)
    pc spRule (fun _=>readerRule)
  let m:=writeHash (beforeHash p) a
  have ms : m.getReg .x2=sp := rfl
  have tail:=back_steps m after ms
  have proof:=(Trace.ordinary firstTr use).trans (Trace.ofSteps tail)
  have count : orderSteps (parity i j)≤7 := by cases parity i j <;> decide
  obtain ⟨_,_,stop,output,stride,_,_,pointer,level,header⟩:=nextRegs s j o a
  refine ⟨_,_,proof,?_,?_,afterPc s j o a st,⟨stride.trans st.stride,stop.trans st.stop,output.trans st.output⟩,pointer,level,?_⟩
  · omega
  · omega
  · rw [header,d.layerHeader,st.stride]
    fin_cases j <;> rfl

end ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestOuter.step
