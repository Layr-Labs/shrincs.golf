import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafHash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardPair
namespace ShrincsGolfCandidate.Sparse2928.SignLeafStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 14000
set_option maxHeartbeats 700000
abbrev W := BitVec.ofNat 64
abbrev sp : Word := 0xffa9c0
def initial := pin (pin SymState.init .x22 0xffdc98) .x25 0xffab18
shrincs_block read := pathRun {} Images.signImage 0x1c9c 8 0x1c7c initial
shrincs_block put := symRunAux {noAlias:=true} (Images.signCode.drop 807) 0x1c9c 7 (pin SymState.init .x2 sp)
def off (q:Fin 3) : Addr := ⟨some (.reg .x14),W (8*q.val)⟩
def keep (r:Reg) := !([Reg.x10,.x11,.x12,.x13,.x14,.x23].contains r)
def lane (i k : Nat) := SignGuardPair.lane i k
def go (i depth : Nat) : Word := if i+1<2^depth then 0x1a10 else 0x1cb8
theorem target (i:Fin 16) : ((W i.val <<< (5:Nat))-(W i.val <<< (3:Nat)))+(0xffab18 : Word)=lane i.val 0 := by revert i;decide +kernel
theorem lane_eq (i:Fin 16) (q:Fin 3) : lane i.val 0+W (8*q.val)=lane i.val q.val :=by revert i q;decide +kernel
theorem access (i:Fin 16) : accessValid (lane i.val 0+16) 8=true ∧ accessValid (lane i.val 0+8) 8=true ∧ accessValid (lane i.val 0+0) 8=true :=by revert i;decide +kernel
theorem shelter (i:Fin 16) (q:Fin 3) : (0xffaa80 : Word)≠lane i.val q.val :=by revert i q;decide +kernel
private theorem storeCopy (s:MachineState) (q:Fin 3) :
   (put.res.toState s).getMem ((off q).eval s)=if q.val=0 then s.getReg .x11 else if q.val=1 then s.getReg .x12 else s.getReg .x10 := by
  fin_cases q
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 0) rfl trivial
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 1) rfl trivial
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 2) rfl trivial
structure Input (s : MachineState) (i depth : Nat) (a : BitVec 256) : Prop where
  pc : s.pc=0x1c7c
  stack : s.getReg .x2=sp
  buf : s.getReg .x22=0xffdc98
  bank : s.getReg .x25=0xffab18
  index : s.getReg .x23=W i
  depthReg : s.getMem 0xffaa80=W depth
  d0 : s.getMem 0xffdc98=a.extractLsb' 0 64
  d1 : s.getMem 0xffdca0=a.extractLsb' 64 64
  d2 : s.getMem 0xffdca8=a.extractLsb' 128 64

structure Output (s t : MachineState) (i d : Nat) (a : BitVec 256) : Prop where
  pc : t.pc=go i d
  index : t.getReg .x23=W (i+1)
  written (q:Fin 3) : t.getMem (lane i q.val)=SignGuardPair.which (loNode129 a) q
  regs (r) : keep r=true → t.getReg r=s.getReg r
  mem (ad) : (∀q:Fin 3,ad≠lane i q.val) → t.getMem ad=s.getMem ad

theorem run (s : MachineState) (i:Fin 16) (depth:Fin 5) (a:BitVec 256) (h:Input s i depth a) :
    ∃ t, Steps Images.signImage s 15 15 t ∧ Output s t i depth a :=by
  let u:=read.res.toState s
  have pre:=path_steps read (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.buf) h.bank)
  have base : u.getReg .x14=lane i.val 0 :=by
    exact (congrArg (fun x:Word=>((x <<< (5:Nat))-(x <<< (3:Nat)))+(0xffab18 : Word)) h.index).trans (target i)
  have atq (q:Fin 3) : (off q).eval u=lane i.val q.val :=
    (congrArg (fun x:Word=>x+W (8*q.val)) base).trans (lane_eq i q)
  have ok : put.res.obligs u :=by
    simp only [Result.obligs,put.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    clear * - i; revert i;decide +kernel
  let t:=put.res.toState u
  have step:=block_steps put (codeAt_drop Images.signImage 0x1c9c 807 rfl (by decide)) (s:=u) ok (pin_entry (init_entry u rfl) h.stack)
  have fr (ad : Word) (no : ∀q:Fin 3,ad≠lane i.val q.val) : t.getMem ad=s.getMem ad := by
    apply Result.toState_getMem_frame put.res u ad
    intro w hw
    simp only [put.res,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with eq|eq|eq <;> subst w
    · exact (atq 2)▸no 2
    · exact (atq 1)▸no 1
    · exact (atq 0)▸no 0
  have it:u.getReg .x23=W i.val:=h.index
  have dd:u.getMem 0xffaa80=W depth.val:=h.depthReg
  refine ⟨t,pre.trans step,?_,?_,?_,?_,fr⟩
  · have go_pc : t.pc = if (BinOp.eval (.w .srl) (u.getReg .x23+1) (u.getMem 0xffaa80))==0 then 0x1a10 else 0x1cb8 :=by
      change (if _ then _ else _)=_; congr 2
    rw [go_pc,it,dd]
    exact (by decide +kernel : ∀ (j:Fin 16) (d:Fin 5), (if (BinOp.eval (.w .srl) (W j.val+1) (W d.val))==0 then 0x1a10 else 0x1cb8)=go j.val d.val) i depth
  · change u.getReg .x23+1=_;rw [it];exact (BitVec.ofNat_add i.val 1).symm
  · intro q
    apply (congrArg t.getMem (atq q).symm).trans ((storeCopy u q).trans ?_)
    fin_cases q
    · exact h.d0
    · exact h.d1
    · change s.getMem 0xffdca8 &&& 1=_;rw [h.d2];exact SignLeafClimb.word_top a
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | exact h.buf.symm | exact h.bank.symm | rfl
end ShrincsGolfCandidate.Sparse2928.SignLeafStore
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafStore.run
