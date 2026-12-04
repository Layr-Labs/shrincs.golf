import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGuard
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
shrincs_block loaded := pathRun {} Images.verifyImage 0x1a2c 9 0x1978 rowStart
def issued (s : MachineState) (hasChild : Bool) (a : BitVec 256) := writeHash (ready hasChild s) a
def resume (s : MachineState) (b : Bool) (a : BitVec 256) := loaded.res.toState (issued s b a)

def keep (r : Reg) : Bool := !([Reg.x5,.x6,.x10,.x11,.x12,.x14,.x15,.x19,.x29,.x30,.x31].contains r)
structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keep r=true → t.getReg r=s.getReg r
  mem : ∀ a : Word,(a.toNat<0xffe7e0 ∨ 0xffe810≤a.toNat) →
    (a.toNat<dst ∨ dst+32≤a.toNat) → (a.toNat<src ∨ src+64≤a.toNat) →
      (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat) → t.getMem a=s.getMem a

theorem resumed (s : MachineState) (b : Bool) (r : BitVec 256) (h : Start s b) :
    let t:=resume s b r
    Steps Images.verifyImage (issued s b r) 9 9 t ∧ t.pc=0x1a2c ∧
    t.getReg .x30=(loNode129 r).1 ∧ t.getReg .x29=(loNode129 r).2.1 ∧ t.getReg .x31=topBit64 (loNode129 r).2.2 ∧
    t.getReg .x19=s.getReg .x18+1280 ∧ Frame s t := by
  intro t
  let mid := issued s b r
  have entered : rowStart.toState mid 0x1978=mid :=
    pin_entry (pin_entry (init_entry mid (by cases b <;> rfl)) (by cases b <;> rfl)) (by cases b <;> rfl)
  have dest : (ready b s).getReg .x12=BitVec.ofNat 64 dst := by cases b <;> rfl
  have lo : mid.getMem 0xffe828=r.extractLsb' 0 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ r _ dest];rfl
  have hi : mid.getMem 0xffe830=r.extractLsb' 64 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ r _ dest];rfl
  have bit : mid.getMem 0xffe838=r.extractLsb' 128 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ r _ dest];rfl
  have one : mid.getMem 0xffe838 &&& 1 = topBit64 (r.extractLsb' 128 1) := by
    rw [bit]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
    simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd];omega
  refine ⟨path_steps loaded trivial entered,rfl,lo,hi,one,?_,⟨?_,?_⟩⟩
  · cases b <;> rfl
  · intro k kr
    cases b <;> cases k <;> first | cases (show false=true from kr) | exact h.stack.symm | exact h.endBuf.symm | rfl
  · intro a temp out input resultOK
    have after := result_frame_outside_constants loaded.res mid result.toNat (result.toNat+24) a resultOK (by decide +kernel)
    have oracle := writeHash_frame_outside (ready b s) r a (BitVec.ofNat 64 dst) dest (by decide) (by change a.toNat<dst ∨ dst+24<a.toNat;omega)
    have taking:=result_frame_outside_constants take.res s 0xffe7e0 0xffe810 a temp (by decide +kernel)
    have placed : (ready b s).getMem a=(take.res.toState s).getMem a := by
      cases b with
      | false => exact result_frame_outside_constants unary.res (take.res.toState s) src (src+64) a input (by decide +kernel)
      | true => exact result_frame_outside_constants binary.res (take.res.toState s) src (src+64) a input (by decide +kernel)
    exact after.trans (oracle.trans (placed.trans taking))

theorem run (ans : Tape) (n : Nat) (s : MachineState) (l i : Nat) (addr : Word) (tip : Node129) (child : Option Node129)
    (h : Guard s l i addr tip child) (lc:l<11) (ic:i<64) :
    let a:=ans n (guardQuery l i addr tip child)
    let t:=resume s child.isSome a
    ∃ k c, Trace Images.verifyImage ans n s k c 1 1 t ∧ k≤85 ∧ c≤214 ∧ t.pc=0x1a2c ∧
      t.getReg .x30=(loNode129 a).1 ∧ t.getReg .x29=(loNode129 a).2.1 ∧ t.getReg .x31=topBit64 (loNode129 a).2.2 ∧
      t.getReg .x19=s.getReg .x18+1280 ∧ Frame s t := by
  intro a t
  obtain ⟨k,tr,b,_⟩:=query ans n s l i addr tip child h lc ic
  obtain ⟨ld,pc,lo,hi,top,head,f⟩:=resumed s child.isSome a h.machine
  exact ⟨_,_,tr.trans (Trace.ofSteps ld),by omega,by omega,pc,lo,hi,top,head,f⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves.run
