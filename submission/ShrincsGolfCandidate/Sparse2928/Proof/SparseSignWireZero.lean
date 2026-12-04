import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireTransfer
namespace ShrincsGolfCandidate.Sparse2928.SignWireZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon SignWireBytes
open SignWireCopy (W written)
set_option maxRecDepth 14000
set_option maxHeartbeats 650000
def pcAt (n len : Nat) : Word := if n=len then 0x2e84 else 0x2e74
def held (r : Reg) : Bool := match r with | .x13 | .x14 => false | _=>true
structure Cursor (s : MachineState) (dst len k : Nat) : Prop where
  pc : s.pc=pcAt k len
  ptr : s.getReg .x13=W (dst+k)
  stop : s.getReg .x12=W (dst+len)
  zero : s.getReg .x11=0

theorem one (s : MachineState) (dst len i : Nat) (small:i<len) (bound:dst+len≤2^24) (cur:Cursor s dst len i) :
    ∃ t,Steps Images.signImage s 4 4 t ∧ Cursor t dst len (i+1) ∧ (∀ r,held r→t.getReg r=s.getReg r) ∧
      ∀ a,t.getByte a=if a=W (dst+i) then 0 else s.getByte a := by
  have pc:=cur.pc.trans (if_neg (Nat.ne_of_lt small))
  have h0:=path_steps SignClear.inc trivial (init_entry s pc)
  let u:=SignClear.inc.res.toState s
  have ptr:u.getReg .x13=W (dst+i):=cur.ptr
  have h1:=SignClear.storeStep u rfl (by rw [ptr];exact byte_valid (by omega))
  let v:=SignClear.stored u
  have path:=block_steps SignClear.rest (codeAt_drop Images.signImage 0x2e7c 1951 rfl (by decide)) trivial (init_entry v rfl)
  let t:=SignClear.rest.res.toState v
  refine ⟨t,(h0.trans h1).trans path,⟨?_,?_,cur.stop,cur.zero⟩,?_,?_⟩
  · change (if !(s.getReg .x13+1==s.getReg .x12) then (0x2e74 : Word) else 0x2e84)=_
    have plus (n : Nat):W n+1=W (n+1):=(BitVec.ofNat_add n 1).symm
    rw [cur.ptr,cur.stop,plus,show dst+i+1=dst+(i+1) by omega]
    by_cases h:i+1=len
    · simp [pcAt,h]
    · have ne:W (dst+(i+1))≠W (dst+len) := by
        intro e;have he:=congrArg BitVec.toNat e
        simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show dst+(i+1)<2^64 by omega),
          Nat.mod_eq_of_lt (show dst+len<2^64 by omega)] at he;omega
      simp [pcAt,h,ne]
  · change s.getReg .x13+1=W _;rw [cur.ptr];exact (BitVec.ofNat_add (dst+i) 1).symm
  · intro r hr;cases r <;> first | rfl | cases (show false=true from hr)
  · intro a
    change (u.setByte (u.getReg .x13) ((s.getReg .x11).truncate 8)).getByte a=_
    rw [byte_at,ptr,cur.zero];rfl

structure Cleared (s t : MachineState) (dst n : Nat) : Prop where
  regs : ∀ r,held r→t.getReg r=s.getReg r
  mem : ∀ a,t.getByte a=if written a dst n then 0 else s.getByte a

theorem clears (s : MachineState) (dst total : Nat) (dstLim : dst+total≤2^24)
    (cur : Cursor s dst total 0) (n : Nat) (bound:n≤total) :
    ∃ t,Steps Images.signImage s (n*4) (n*4) t ∧ Cursor t dst total n ∧ Cleared s t dst n := by
  induction n with
  | zero =>exact ⟨s,.refl s,cur,fun _ _=>rfl,fun a=>by simp [written]⟩
  | succ n ih =>
    obtain ⟨t,path,now,pre⟩:=ih (by omega)
    obtain ⟨u,step,next,regs,bytes⟩:=one t dst total n (by omega) dstLim now
    have dstW:(W (dst+n)).toNat=dst+n:=Nat.mod_eq_of_lt (by omega)
    refine ⟨u,(path.trans step).of_eq (Nat.succ_mul n 4).symm (Nat.succ_mul n 4).symm,next,
      fun r hr=>(regs r hr).trans (pre.regs r hr),?_⟩
    intro a;rw [bytes];by_cases eq:a=W (dst+n)
    · subst a;rw [if_pos rfl,if_pos (show written _ dst (n+1) by unfold written;rw [dstW];omega)]
    · rw [if_neg eq,pre.mem]
      have neq:a.toNat≠dst+n := fun h=>eq (BitVec.eq_of_toNat_eq (h.trans dstW.symm))
      rw [if_congr (show written a dst n ↔ written a dst (n+1) by unfold written;omega) rfl rfl]

theorem full (s : MachineState) (dst total : Nat) (dstLim:dst+total≤2^24) (cur : Cursor s dst total 0) :
    ∃ t,Steps Images.signImage s (total*4) (total*4) t ∧ t.pc=0x2e84 ∧ Cleared s t dst total := by
  obtain ⟨t,p,c,f⟩:=clears s dst total dstLim cur total (by omega)
  exact ⟨t,p,c.pc.trans (if_pos rfl),f⟩
end ShrincsGolfCandidate.Sparse2928.SignWireZero
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireZero.full
