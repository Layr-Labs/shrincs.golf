import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtTip
namespace ShrincsGolfCandidate.Sparse2928.SignHtStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

def start := pin SymState.init .x2 sp
shrincs_block store := symRunAux {} (Images.signCode.drop 1241) 0x2364 7 start

def slot (d : Nat) : Word := BitVec.ofNat 64 (0xff7a58+24*d)
def keep : Reg→Bool
  | .x13 | .x14 | .x20 =>false
  | _=>true
def next (d lim : Nat) : Word := if d=lim then 0x2520 else 0x2380

structure Stored (s t : MachineState) (d : Fin 22) (lim:Fin 23) (tip : Node129) : Prop where
  pc : t.pc=next (d.val+1) lim.val
  index : t.getReg .x20=BitVec.ofNat 64 (d.val+1)
  regs (r) : keep r=true → t.getReg r=s.getReg r
  low : t.getMem (slot d.val)=tip.1
  high : t.getMem (slot d.val+8)=tip.2.1
  top : t.getMem (slot d.val+16)=topBit64 tip.2.2
  frame (a : Word) (e0 : a≠slot d.val) (e1 : a≠slot d.val+8) (e2 : a≠slot d.val+16) :
    t.getMem a=s.getMem a

private def location (offset : Word) : Addr := ⟨some (.reg .x14),0xff7a58+offset⟩

theorem run (s : MachineState) (d : Fin 22) (lim:Fin 23) (x : Node129) (pc : s.pc=0x2364) (base : s.getReg .x2=sp)
    (idx : s.getReg .x20=BitVec.ofNat 64 d.val) (off : s.getReg .x14=BitVec.ofNat 64 (24*d.val))
    (last : s.getReg .x27=BitVec.ofNat 64 lim.val) (lo : s.getReg .x10=x.1) (hi : s.getReg .x11=x.2.1)
    (top : s.getReg .x12=topBit64 x.2.2) : let t:=store.res.toState s
    Steps Images.signImage s 7 7 t ∧ Stored s t d lim x := by
  intro t
  have val : store.res.obligs s := by
    simp only [Result.obligs,store.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,off]
    clear * - d;revert d;decide +kernel
  have phys:=block_steps store (codeAt_drop Images.signImage 0x2364 1241 rfl (by decide)) val
    (pin_entry (init_entry s pc) base)
  have address (k : Fin 3) : (location (8*k.val)).eval s=slot d.val+BitVec.ofNat 64 (8*k.val) := by
    change s.getReg .x14+_=_
    rw [off];clear * - d k;revert d k;decide +kernel
  have addr0 : (location 0).eval s=slot d.val := (address 0).trans (BitVec.add_zero _)
  refine ⟨phys,?_,?_,?_,?_,?_,?_,?_⟩
  · change (if s.getReg .x20+1==s.getReg .x27 then (0x2520 : Word) else 0x2380)=_
    rw [idx,last];clear * - d lim;revert d lim;decide +kernel
  · change s.getReg .x20+1=_;rw [idx];clear * - d;revert d;decide +kernel
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact base.symm | rfl
  · have a:=Result.toState_getMem_of_read store.res s (cfg:={}) (k:=location 0) rfl trivial
    rw [←addr0];exact a.trans lo
  · have a:=Result.toState_getMem_of_read store.res s (cfg:={}) (k:=location 8) rfl trivial
    exact (address 1)▸a.trans hi
  · have a:=Result.toState_getMem_of_read store.res s (cfg:={}) (k:=location 16) rfl trivial
    exact (address 2)▸a.trans top
  · intro a h0 h1 h2
    apply Result.toState_getMem_frame
    intro z hz
    simp only [store.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (address 2)▸h2
    · exact (address 1)▸h1
    · exact addr0▸h0
end ShrincsGolfCandidate.Sparse2928.SignHtStore
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtStore.run
