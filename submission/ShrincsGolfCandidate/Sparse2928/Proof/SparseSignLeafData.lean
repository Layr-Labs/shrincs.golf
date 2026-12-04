import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafGather
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardPair
namespace ShrincsGolfCandidate.Sparse2928.SignLeafData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
abbrev W := BitVec.ofNat 64
abbrev sp := SignLeafGather.sp
def idx (owner leaf : Nat) := (16*owner+leaf)%256
def lane (j k : Nat) := W (0xffc498+24*j+8*k)
shrincs_block location := pathRun {} Images.signImage 0x1bec 14 0x1bb4 (pin SymState.init .x2 sp)
shrincs_block copy := pathRun {} Images.signImage 0x1c0c 8 0x1bec (pin SymState.init .x2 sp)
def held (r:Reg) := !([Reg.x10,.x11,.x12,.x13,.x14,.x15].contains r)
def stored (a:Word) := a.toNat<0xffaae8 ∨ 0xffab18≤a.toNat

private theorem offset_nat (x:Word) (n:Nat) (h:x=W n) :
    ((x &&& 255) <<< (5:Nat))-((x &&& 255) <<< (3:Nat))=W (24*(n%256)) := by
  subst x
  have mask:W n &&& 255=W (n%256) :=by
    apply BitVec.eq_of_toNat_eq
    simp [W,BitVec.toNat_and,Nat.and_two_pow_sub_one_eq_mod (n:=8),Nat.mod_mod_of_dvd]
    omega
  rw [mask]
  exact (by decide +kernel : ∀ i:Fin 256,(W i.val <<< (5:Nat))-(W i.val <<< (3:Nat))=W (24*i.val)) ⟨_,Nat.mod_lt _ (by decide)⟩
theorem formula (owner i : Nat) :
    (((W i+W (16*owner)) &&& 255) <<< (5:Nat))-(((W i+W (16*owner)) &&& 255) <<< (3:Nat))+0xffc498 =
      lane (idx owner i) 0 :=by
  rw [offset_nat _ (16*owner+i) (by rw [←BitVec.ofNat_add,Nat.add_comm])]
  unfold lane idx;rw [show 0xffc498=(W 0xffc498:Word) from rfl,←BitVec.ofNat_add]
  exact congrArg W (by omega)
structure Input (s:MachineState) (owner i:Nat) (tip child:Node129) : Prop where
  pc:s.pc=0x1bb4
  stack:s.getReg .x2=sp
  index:s.getReg .x23=W i
  shift:s.getMem 0xffaa88=W (16*owner)
  low:s.getReg .x10=tip.1
  high:s.getReg .x11=tip.2.1
  bit:s.getReg .x12=topBit64 tip.2.2
  old (q:Fin 3):s.getMem (lane (idx owner i) q.val)=SignGuardPair.which child q
structure Output (s t:MachineState) (x y:Node129) : Prop where
  pc:t.pc=0x1c0c
  zero0:t.getReg .x13=0
  zero1:t.getReg .x14=0
  x0:t.getMem 0xffaae8=x.1
  x1:t.getMem 0xffaaf0=x.2.1
  x2:t.getMem 0xffaaf8=topBit64 x.2.2
  y0:t.getMem 0xffab00=y.1
  y1:t.getMem 0xffab08=y.2.1
  y2:t.getMem 0xffab10=topBit64 y.2.2
  regs (r):held r=true→t.getReg r=s.getReg r
  mem (a):stored a→t.getMem a=s.getMem a
private theorem offset (j:Nat) (k:Fin 3) : lane j 0+W (8*k.val)=lane j k.val := by
  unfold lane;rw [←BitVec.ofNat_add];rfl
private theorem safe (j:Fin 256) : accessValid (lane j.val 0+0) 8=true ∧ accessValid (lane j.val 0+8) 8=true ∧ accessValid (lane j.val 0+16) 8=true :=by revert j;decide +kernel

private theorem child0 (u:MachineState) : (copy.res.toState u).getMem 0xffab00=u.getMem (u.getReg .x10) := rfl
private theorem child1 (u:MachineState) : (copy.res.toState u).getMem 0xffab08=u.getMem (u.getReg .x10+8) := rfl
private theorem child2 (u:MachineState) : (copy.res.toState u).getMem 0xffab10=u.getMem (u.getReg .x10+16) := rfl

theorem run (s:MachineState) (owner i:Nat) (tip child:Node129) (h:Input s owner i tip child) :
    ∃ t,Steps Images.signImage s 22 22 t ∧ Output s t tip child :=by
  let u:=location.res.toState s
  have pre:=path_steps location (s:=s) trivial (pin_entry (init_entry s h.pc) h.stack)
  let j:Fin 256:=⟨idx owner i,Nat.mod_lt _ (by decide)⟩
  have ptr : u.getReg .x10=lane j.val 0 :=by
    change _=_;rw [←formula owner i]
    change (((s.getReg .x23+s.getMem 0xffaa88) &&& 255) <<< (5:Nat))-(((s.getReg .x23+s.getMem 0xffaa88) &&& 255) <<< (3:Nat))+0xffc498 = _
    rw [h.index,h.shift]
  have ok : copy.res.obligs u :=by
    simp only [Result.obligs,copy.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    have a:=safe j;tauto
  let t:=copy.res.toState u
  have copied:=path_steps copy (s:=u) ok (pin_entry (init_entry u rfl) (show u.getReg .x2=sp from rfl))
  have atq (q:Fin 3) : u.getReg .x10+W (8*q.val)=lane j.val q.val :=(congrArg (fun x:Word=>x+W (8*q.val)) ptr).trans (offset _ _)
  have storedq (q:Fin 3):u.getMem (u.getReg .x10+W (8*q.val))=SignGuardPair.which child q :=by
    rw [atq];apply (result_frame_outside_constants location.res s 0xffaae8 0xffaaf8 _ (Or.inr ?_) (by decide +kernel)).trans (h.old q)
    exact (by decide +kernel : ∀ j:Fin 256,∀ q:Fin 3,0xffaaf8≤(lane j.val q.val).toNat) j q
  have at0:u.getMem (u.getReg .x10)=child.1:=(congrArg u.getMem (BitVec.add_zero _).symm).trans (storedq 0)
  refine ⟨t,pre.trans copied,rfl,rfl,rfl,h.low,h.high,h.bit,(child0 u).trans at0,(child1 u).trans (storedq 1),(child2 u).trans (storedq 2),?_,?_⟩
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | rfl
  · intro a ha
    exact (result_frame_outside_constants copy.res u 0xffaae8 0xffab18 a ha (by decide +kernel)).trans (result_frame_outside_constants location.res s 0xffaae8 0xffab18 a ha (by decide +kernel))
end ShrincsGolfCandidate.Sparse2928.SignLeafData
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafData.run
