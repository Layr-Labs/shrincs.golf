import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireBytes
namespace ShrincsGolfCandidate.Sparse2928.SignWireCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon SignWireBytes
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
def get (s : MachineState) (a : Nat) := s.getByte (W a)
def keep (r : Reg) : Bool := match r with | .x11 | .x13 | .x14 | .x15 => false | _ => true
def pcAt (i total : Nat) : Word := if i=total then 0x2e64 else 0x2e4c
structure Cursor (s : MachineState) (src dst total i : Nat) : Prop where
  pc : s.pc=pcAt i total
  source : s.getReg .x11=W (src+i)
  dest : s.getReg .x13=W (dst+i)
  stop : s.getReg .x12=W (dst+total)

private theorem plus (n : Nat) : W n+1=W (n+1) := (BitVec.ofNat_add n 1).symm
def load (s : MachineState) := (s.setReg .x14 ((s.getByte (s.getReg .x11)).zeroExtend 64)).setPC (s.pc+4)
def store (s : MachineState) := (s.setByte (s.getReg .x13) ((s.getReg .x14).truncate 8)).setPC (s.pc+4)
theorem loadStep (s : MachineState) (pc:s.pc=0x2e4c) (valid:accessValid (s.getReg .x11) 1) :
    Steps Images.signImage s 1 1 (load s) := by
  have f : fetch Images.signImage s=some (.base (.LBU .x14 .x11 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (.refl _)
  rw [classify_sound (m:=.load .bu .x14 .x11 0) rfl]
  change (if accessValid (s.getReg .x11+0) 1 then some ((s.setReg .x14 (LoadKind.bu.read s (s.getReg .x11+0))).setPC (s.pc+4)) else none)=_
  have z:s.getReg .x11+(0 : Word)=s.getReg .x11 := by apply BitVec.eq_of_toNat_eq;simp
  rw [z,if_pos valid];rfl
theorem storeStep (s : MachineState) (pc:s.pc=0x2e58) (valid:accessValid (s.getReg .x13) 1) :
    Steps Images.signImage s 1 1 (store s) := by
  have f : fetch Images.signImage s=some (.base (.SB .x13 .x14 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (.refl _)
  rw [classify_sound (m:=.store .b .x13 .x14 0) rfl]
  change (if accessValid (s.getReg .x13+0) 1 then some ((StoreKind.b.write s (s.getReg .x13+0) (s.getReg .x14)).setPC (s.pc+4)) else none)=_
  have z:s.getReg .x13+(0 : Word)=s.getReg .x13 := by apply BitVec.eq_of_toNat_eq;simp
  rw [z,if_pos valid];rfl
shrincs_block middle := pathRun {} Images.signImage 0x2e58 2 0x2e50 SymState.init
shrincs_block last := symRunAux {} (Images.signCode.drop 1943) 0x2e5c 2 SymState.init

theorem one (s : MachineState) (src dst total i : Nat) (within:i<total) (srcLim:src+total≤2^24)
    (dstLim:dst+total≤2^24) (cur:Cursor s src dst total i) :
    ∃ t,Steps Images.signImage s 6 6 t ∧ Cursor t src dst total (i+1) ∧
      (∀ r,keep r→t.getReg r=s.getReg r) ∧
      ∀ a,t.getByte a=if a=W (dst+i) then get s (src+i) else s.getByte a := by
  have pc:=cur.pc.trans (if_neg (Nat.ne_of_lt within))
  have h0:=loadStep s pc (by rw [cur.source];exact byte_valid (by omega))
  let u:=load s
  have upc:u.pc=0x2e50 := by change s.pc+4=_;rw [pc];rfl
  have h1:=path_steps middle (s:=u) trivial (init_entry u upc)
  let v:=middle.res.toState u
  have vdst:v.getReg .x13=W (dst+i):=cur.dest
  have h2:=storeStep v rfl (by rw [vdst];exact byte_valid (by omega))
  let z:=store v
  have h3:=block_steps last (s:=z) (codeAt_drop Images.signImage 0x2e5c 1943 rfl (by decide)) trivial (init_entry z rfl)
  let t:=last.res.toState z
  refine ⟨t,((h0.trans h1).trans h2).trans h3,⟨?_,?_,?_,cur.stop⟩,?_,?_⟩
  · change (if !(s.getReg .x13+1==s.getReg .x12) then (0x2e4c:Word) else 0x2e64)=pcAt (i+1) total
    rw [cur.dest,cur.stop,plus,show dst+i+1=dst+(i+1) by omega]
    by_cases e:i+1=total
    · simp [pcAt,e]
    · have ne:W (dst+(i+1))≠W (dst+total) := by
        intro he;have h:=congrArg BitVec.toNat he
        simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show dst+(i+1)<2^64 by omega),
          Nat.mod_eq_of_lt (show dst+total<2^64 by omega)] at h;omega
      simp [pcAt,e,ne]
  · change s.getReg .x11+1=W _;rw [cur.source,plus];congr 1 <;> omega
  · change s.getReg .x13+1=W _;rw [cur.dest,plus];congr 1 <;> omega
  · intro r hr;cases r <;> first | rfl | cases (show false=true from hr)
  · intro a
    have val:(v.getReg .x14).truncate 8=get s (src+i) := by
      change (((s.getByte (s.getReg .x11)).zeroExtend 64).truncate 8)=_
      rw [cur.source];apply BitVec.eq_of_getLsbD_eq;intro k hk
      simp [get,BitVec.truncate,BitVec.zeroExtend,hk,show k<64 by omega]
    change (v.setByte (v.getReg .x13) _).getByte a=_
    rw [byte_at,val,vdst]
    rfl

end ShrincsGolfCandidate.Sparse2928.SignWireCopy
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireCopy.one
