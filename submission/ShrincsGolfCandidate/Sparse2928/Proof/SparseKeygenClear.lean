import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeedCopy
namespace ShrincsGolfCandidate.Sparse2928.KeygenClear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

def address (lo i : Nat) : Word := BitVec.ofNat 64 (lo+i)
def stepPC (n i : Nat) : Word := if i=n then 0x1800 else 0x17f0
def keep (r : Reg) := r∉[Reg.x12,.x13,.x14]

structure Frame (lo n : Nat) (s t : MachineState) : Prop where
  regs (r) : keep r→t.getReg r=s.getReg r
  mem (a : Word) : a.toNat<lo ∨ lo+n≤a.toNat→t.getMem a=s.getMem a

theorem Frame.trans {s t u : MachineState} {lo n : Nat} (a : Frame lo n s t) (b : Frame lo n t u) : Frame lo n s u :=
  ⟨fun r h=>(b.regs r h).trans (a.regs r h),fun a' h=>(b.mem a' h).trans (a.mem a' h)⟩

structure Byte (lo n : Nat) (s : MachineState) (i : Nat) : Prop where
  pc : s.pc=stepPC n i
  cursor : s.getReg .x13=address lo i
  stop : s.getReg .x12=address lo n

shrincs_block inc := pathRun {} Images.keygenImage 0x17f4 1 0x17f0 SymState.init
shrincs_block rest := symRunAux {} (Images.keygenCode.drop 510) 0x17f8 2 SymState.init

def stored (s : MachineState) :=
  ((s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setPC (s.pc+4))

theorem storeStep (s : MachineState) (pc : s.pc=0x17f4) (valid : accessValid (s.getReg .x13) 1) :
    Steps Images.keygenImage s 1 1 (stored s) := by
  have fetchOk : fetch Images.keygenImage s=some (.base (.SB .x13 .x11 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step fetchOk _ (.refl _)
  rw [classify_sound (m:=.store .b .x13 .x11 0) rfl]
  change (if accessValid (s.getReg .x13+0) 1 then some ((StoreKind.write s (s.getReg .x13+0) (s.getReg .x11) .b).setPC (s.pc+4)) else none)=_
  have z : s.getReg .x13+(0 : Word)=s.getReg .x13 := by apply BitVec.eq_of_toNat_eq;simp
  rw [z,if_pos valid];rfl


theorem byte (lo n : Nat) (small : lo+n≤2^24) (aligned : lo%8=0) (s : MachineState) (i : Fin n)
    (h : Byte lo n s i.val) : ∃ t,Steps Images.keygenImage s 4 4 t ∧ Frame lo n s t ∧ Byte lo n t (i.val+1) := by
  have p : s.pc=0x17f0:=h.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have first:=path_steps inc (s:=s) trivial (init_entry s p)
  let u:=inc.res.toState s
  have at' : u.getReg .x13=address lo i.val:=h.cursor
  have valid : accessValid (u.getReg .x13) 1 := by
    rw [at'];unfold accessValid rangeValid address
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show lo+i.val<2^64 by omega)]
    simp only [Nat.mod_one,decide_true,Bool.and_true,decide_eq_true_eq];change lo+i.val+1≤2^24;omega
  have write:=storeStep u rfl valid
  let v:=stored u
  have steps:=block_steps rest (codeAt_drop Images.keygenImage 0x17f8 510 rfl (by decide)) trivial (init_entry v (show v.pc=0x17f8 by rfl))
  let t:=rest.res.toState v
  refine ⟨t,(first.trans write).trans steps,⟨?_,?_⟩,⟨?_,?_,h.stop⟩⟩
  · intro r hr;cases r <;> first | exact False.elim (absurd hr (by unfold keep;decide)) | rfl
  · intro a ha;change (u.setMem (alignToDword (u.getReg .x13)) _).getMem a=s.getMem a
    rw [getMem_setMem,if_neg]
    · rfl
    · intro e;rw [e,at',alignToDword_toNat] at ha;unfold address at ha
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ha;omega
  · change (if !(s.getReg .x13+1==s.getReg .x12) then (0x17f0 : Word) else 0x1800)=_
    rw [h.cursor,h.stop];unfold stepPC
    have add : address lo i.val+1=address lo (i.val+1) := by
      unfold address;change BitVec.ofNat 64 _+BitVec.ofNat 64 1=_;rw [← BitVec.ofNat_add];congr 1 <;> omega
    rw [add];by_cases eq:i.val+1=n
    · rw [if_pos eq,eq];simp
    · have ne : address lo (i.val+1)≠address lo n := by
        intro e;have e':=congrArg BitVec.toNat e;unfold address at e'
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show lo+(i.val+1)<2^64 by omega),Nat.mod_eq_of_lt (show lo+n<2^64 by omega)] at e';omega
      simp [eq,ne]
  · change s.getReg .x13+1=_;rw [h.cursor];unfold address
    change BitVec.ofNat 64 _+BitVec.ofNat 64 1=_;rw [←BitVec.ofNat_add];congr 1 <;> omega

theorem loop (lo n : Nat) (small : lo+n≤2^24) (aligned : lo%8=0) (s : MachineState) (h : Byte lo n s 0)
    (k : Nat) (bound : k≤n) :
    ∃ t,Steps Images.keygenImage s (4*k) (4*k) t ∧ Frame lo n s t ∧ Byte lo n t k := by
  induction k with
  | zero => exact ⟨s,.refl s,⟨fun _ _=>rfl,fun _ _=>rfl⟩,h⟩
  | succ k ih =>
    obtain ⟨t,h1,frm,state⟩:=ih (by omega)
    obtain ⟨u,h2,fr',next⟩:=byte lo n small aligned t ⟨k,by omega⟩ state
    exact ⟨u,(h1.trans h2).of_eq (by omega) (by omega),frm.trans fr',next⟩
end ShrincsGolfCandidate.Sparse2928.KeygenClear
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenClear.loop
