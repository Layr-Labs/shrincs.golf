import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireNodes
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireClear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

/-- The 4,320-byte node array overwritten by both initialization loops. -/
def outside (a : Word) := a.toNat<0xffecc8 ∨ 0xfffda8≤a.toNat
def byteAddr (n : Nat) : Word := BitVec.ofNat 64 (0xffecc8+n)
def bytePC (n : Nat) : Word := if n=4320 then 0x26f0 else 0x26e0
def wordAddr (n : Nat) : Word := BitVec.ofNat 64 (0xffecd8+24*n)
def wordPC (n : Nat) : Word := if n=180 then 0x2390 else 0x237c

def unchanged (r : Reg) : Bool :=
  match r with | .x10 | .x11 | .x12 | .x13 | .x14 => false | _ => true
structure Frame (s t : MachineState) : Prop where
  regs (r : Reg) (h : unchanged r) : t.getReg r=s.getReg r
  mem (a : Word) (h : outside a) : t.getMem a=s.getMem a

theorem Frame.refl (s : MachineState) : Frame s s := ⟨fun _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.trans {s t u : MachineState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨fun r h=>(b.regs r h).trans (a.regs r h),fun x h=>(b.mem x h).trans (a.mem x h)⟩

shrincs_block inc := pathRun {} Images.verifyImage 0x26e4 1 0x26e0 SymState.init
shrincs_block rest := symRunAux {} (Images.verifyCode.drop 1466) 0x26e8 2 SymState.init

def stored (s : MachineState) :=
  ((s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setPC (s.pc+4))

theorem storeStep (s : MachineState) (pc : s.pc=0x26e4) (valid : accessValid (s.getReg .x13) 1) :
    Steps Images.verifyImage s 1 1 (stored s) := by
  have fetchOk : fetch Images.verifyImage s=some (.base (.SB .x13 .x11 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step fetchOk _ (.refl _)
  rw [classify_sound (m:=.store .b .x13 .x11 0) rfl]
  change (if accessValid (s.getReg .x13+0) 1 then some ((StoreKind.write s (s.getReg .x13+0) (s.getReg .x11) .b).setPC (s.pc+4)) else none)=_
  have z : s.getReg .x13+(0 : Word)=s.getReg .x13 := by apply BitVec.eq_of_toNat_eq;simp
  rw [z,if_pos valid];rfl

private theorem alignRange (i : Fin 4320) : 0xffecc8≤(alignToDword (byteAddr i.val)).toNat ∧
    (alignToDword (byteAddr i.val)).toNat<0xfffda8 := by
  rw [alignToDword_toNat];unfold byteAddr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

structure Byte (s : MachineState) (n : Nat) : Prop where
  pc : s.pc=bytePC n
  cursor : s.getReg .x13=byteAddr n
  stop : s.getReg .x12=0xfffda8

theorem oneByte (s : MachineState) (i : Fin 4320) (state : Byte s i.val) :
    ∃ t,Steps Images.verifyImage s 4 4 t ∧ Frame s t ∧ Byte t (i.val+1) := by
  have firstPC : s.pc=0x26e0 := state.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have first:=path_steps inc (s:=s) trivial (init_entry s firstPC)
  let u:=inc.res.toState s
  have ptr : u.getReg .x13=byteAddr i.val:=state.cursor
  have valid : accessValid (u.getReg .x13) 1 := by
    rw [ptr];unfold accessValid rangeValid byteAddr
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 0xffecc8+i.val<2^64 by omega)]
    change _;simp only [Nat.mod_one,decide_true,Bool.and_true,decide_eq_true_eq];change 0xffecc8+i.val+1≤2^24;omega
  have write:=storeStep u rfl valid
  let v:=stored u
  have vpc : v.pc=0x26e8:=rfl
  have last:=block_steps rest (codeAt_drop Images.verifyImage 0x26e8 1466 rfl (by decide)) trivial (init_entry v vpc)
  let t:=rest.res.toState v
  refine ⟨t,(first.trans write).trans last,⟨?_,?_⟩,⟨?_,?_,state.stop⟩⟩
  · intro r h;cases r <;> first | rfl | cases (show false=true from h)
  · intro a h
    change (u.setMem (alignToDword (u.getReg .x13)) _).getMem a=s.getMem a
    rw [getMem_setMem,if_neg]
    · rfl
    · intro e;rw [e,ptr] at h;have bounds:=alignRange i;unfold outside at h;omega
  · change (if !(s.getReg .x13+1==s.getReg .x12) then (0x26e0 : Word) else 0x26f0)=_
    rw [state.cursor,state.stop];unfold bytePC
    have add : byteAddr i.val+1=byteAddr (i.val+1) := by unfold byteAddr;change BitVec.ofNat 64 _+BitVec.ofNat 64 1=_;rw [← BitVec.ofNat_add];congr 1 <;> omega
    rw [add];by_cases eq:i.val+1=4320
    · rw [if_pos eq,eq];rfl
    · have ne : byteAddr (i.val+1)≠0xfffda8 := by
        intro e;have n:=congrArg BitVec.toNat e;unfold byteAddr at n;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at n
        change 0xffecc8+(i.val+1)=0xfffda8 at n;omega
      simp [eq];exact ne
  · change s.getReg .x13+1=_;rw [state.cursor];unfold byteAddr
    change BitVec.ofNat 64 _+BitVec.ofNat 64 1=_;rw [← BitVec.ofNat_add];congr 1 <;> omega

structure Row (s : MachineState) (n : Nat) : Prop where
  pc : s.pc=wordPC n
  cursor : s.getReg .x10=wordAddr n
  stop : s.getReg .x11=0xfffdb8

shrincs_block clearRow := symRunAux {} (Images.verifyCode.drop 1247) 0x237c 5 SymState.init

theorem oneRow (s : MachineState) (i : Fin 180) (state : Row s i.val) :
    ∃ t,Steps Images.verifyImage s 5 5 t ∧ Frame s t ∧ Row t (i.val+1) := by
  have pc : s.pc=0x237c := state.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have valid : clearRow.res.obligs s := by
    simp only [Result.obligs,clearRow.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,state.cursor]
    clear pc state s;revert i;decide +kernel
  have path := block_steps clearRow (codeAt_drop Images.verifyImage 0x237c 1247 rfl (by decide)) valid (init_entry s pc)
  refine ⟨_,path,⟨?_,?_⟩,⟨?_,?_,state.stop⟩⟩
  · intro r h;cases r <;> first | rfl | cases (show false=true from h)
  · intro a out
    apply Result.toState_getMem_frame
    intro v hv
    have bound : ∀ j : Fin 180, (0xffecc8≤(wordAddr j.val+0#64).toNat ∧ (wordAddr j.val+0#64).toNat<0xfffda8) ∧
      (0xffecc8≤(wordAddr j.val+18446744073709551608#64).toNat ∧ (wordAddr j.val+18446744073709551608#64).toNat<0xfffda8) ∧
      (0xffecc8≤(wordAddr j.val+18446744073709551600#64).toNat ∧ (wordAddr j.val+18446744073709551600#64).toNat<0xfffda8) := by decide +kernel
    have b:=bound i
    simp only [clearRow.res,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    all_goals intro eq;simp only [Addr.eval,E.eval,state.cursor] at eq;rw [eq] at out;unfold outside at out;omega
  · change (if !(s.getReg .x10+24==s.getReg .x11) then (0x237c : Word) else 0x2390)=_
    rw [state.cursor,state.stop];clear path state pc valid s;revert i;decide +kernel
  · change s.getReg .x10+24=_;rw [state.cursor];clear path state pc valid s;revert i;decide +kernel

theorem walk {N price : Nat} {P : MachineState→Nat→Prop}
    (advance : ∀ (s : MachineState) (i : Fin N),P s i.val →
      ∃ t,Steps Images.verifyImage s price price t ∧ Frame s t ∧ P t (i.val+1))
    (s : MachineState) (initial : P s 0) (n : Nat) (bound : n≤N) :
    ∃ t,Steps Images.verifyImage s (n*price) (n*price) t ∧ Frame s t ∧ P t n := by
  induction n with
  | zero => rw [Nat.zero_mul];exact ⟨s,.refl s,Frame.refl s,initial⟩
  | succ n ih =>
    obtain ⟨t,path,fr,stage⟩:=ih (by omega)
    obtain ⟨u,more,fr',done⟩:=advance t ⟨n,by omega⟩ stage
    exact ⟨u,(path.trans more).of_eq (Nat.succ_mul n price).symm (Nat.succ_mul n price).symm,fr.trans fr',done⟩

theorem allBytes (s : MachineState) (initial : Byte s 0) :
    ∃ t,Steps Images.verifyImage s 17280 17280 t ∧ Frame s t ∧ Byte t 4320 :=
  walk oneByte s initial 4320 (by decide)

theorem allRows (s : MachineState) (initial : Row s 0) :
    ∃ t,Steps Images.verifyImage s 900 900 t ∧ Frame s t ∧ Row t 180 :=
  walk oneRow s initial 180 (by decide)

end ShrincsGolfCandidate.Sparse2928.VerifyWireClear
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireClear.allRows
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireClear.allBytes
