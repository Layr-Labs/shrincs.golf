import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenClear
namespace ShrincsGolfCandidate.Sparse2928.KeygenArrayClear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
def wordAddr (n : Nat) : Word := BitVec.ofNat 64 (0xff9cf8+24*n)
def wordPC (n : Nat) : Word := if n=1024 then 0x10cc else 0x10b8
def unchanged (r : Reg) : Bool := r != .x10
def outside (a : Word) := a.toNat<0xff9ce8 ∨ 0xfffce8≤a.toNat
structure Frame (s t : MachineState) : Prop where
  regs (r) : unchanged r=true → t.getReg r=s.getReg r
  mem (a) : outside a → t.getMem a=s.getMem a
theorem Frame.refl (s : MachineState) : Frame s s := ⟨fun _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.trans {s t u : MachineState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨fun r hr=>(b.regs r hr).trans (a.regs r hr),fun x h=>(b.mem x h).trans (a.mem x h)⟩
structure Row (s : MachineState) (n : Nat) : Prop where
  pc : s.pc=wordPC n
  cursor : s.getReg .x10=wordAddr n
  stop : s.getReg .x11=0xfffcf8

shrincs_block clearRow := symRunAux {} (Images.keygenCode.drop 46) 0x10b8 5 SymState.init

private theorem bounds : ∀ j : Fin 1024, (0xff9ce8≤(wordAddr j.val+0#64).toNat ∧ (wordAddr j.val+0#64).toNat<0xfffce8) ∧
      (0xff9ce8≤(wordAddr j.val+18446744073709551608#64).toNat ∧ (wordAddr j.val+18446744073709551608#64).toNat<0xfffce8) ∧
      (0xff9ce8≤(wordAddr j.val+18446744073709551600#64).toNat ∧ (wordAddr j.val+18446744073709551600#64).toNat<0xfffce8) := by
  decide +kernel
private theorem allowed (i : Fin 1024) : accessValid (wordAddr i.val+0) 8=true ∧
    accessValid (wordAddr i.val+(-8)) 8=true ∧ accessValid (wordAddr i.val+(-16)) 8=true := by
  revert i;decide +kernel
theorem oneRow (s : MachineState) (i : Fin 1024) (state : Row s i.val) :
    ∃ t,Steps Images.keygenImage s 5 5 t ∧ Frame s t ∧ Row t (i.val+1) := by
  have pc : s.pc=0x10b8 := state.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have valid : clearRow.res.obligs s := by
    simp only [Result.obligs,clearRow.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,state.cursor]
    exact allowed i
  have path := block_steps clearRow (codeAt_drop Images.keygenImage 0x10b8 46 rfl (by decide)) valid (init_entry s pc)
  refine ⟨_,path,⟨?_,?_⟩,⟨?_,?_,state.stop⟩⟩
  · intro r h;cases r <;> first | cases (show false=true from h) | rfl
  · intro a out
    apply Result.toState_getMem_frame
    intro v hv
    have b:=bounds i
    simp only [clearRow.res,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    all_goals intro eq;simp only [Addr.eval,E.eval,state.cursor] at eq;rw [eq] at out;unfold outside at out;omega
  · change (if !(s.getReg .x10+24==s.getReg .x11) then (0x10b8 : Word) else 0x10cc)=_
    rw [state.cursor,state.stop];clear path state pc valid s;revert i;decide +kernel
  · change s.getReg .x10+24=_;rw [state.cursor];clear path state pc valid s;revert i;decide +kernel

theorem walk {N price : Nat} {P : MachineState→Nat→Prop}
    (advance : ∀ (s : MachineState) (i : Fin N),P s i.val →
      ∃ t,Steps Images.keygenImage s price price t ∧ Frame s t ∧ P t (i.val+1))
    (s : MachineState) (initial : P s 0) (n : Nat) (bound : n≤N) :
    ∃ t,Steps Images.keygenImage s (n*price) (n*price) t ∧ Frame s t ∧ P t n := by
  induction n with
  | zero => rw [Nat.zero_mul];exact ⟨s,.refl s,Frame.refl s,initial⟩
  | succ n ih =>
    obtain ⟨t,path,fr,stage⟩:=ih (by omega)
    obtain ⟨u,more,fr',done⟩:=advance t ⟨n,by omega⟩ stage
    exact ⟨u,(path.trans more).of_eq (Nat.succ_mul n price).symm (Nat.succ_mul n price).symm,fr.trans fr',done⟩

theorem allRows (s : MachineState) (initial : Row s 0) :
    ∃ t,Steps Images.keygenImage s 5120 5120 t ∧ Frame s t ∧ Row t 1024 :=
  walk oneRow s initial 1024 (by decide)
end ShrincsGolfCandidate.Sparse2928.KeygenArrayClear
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenArrayClear.allRows
