import ShrincsGolfCandidate.Caps2833.Signer.AuthRoute

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def livePath (s : MachineState) (heap : Nat → Logical.Dig) : Nat → Nat → Prop
 | 0,_=>True
 | n+1,i=>has s (sibling i) (heap (sibling i)) ∧ livePath s heap n (i/2)
def touches (k n : Nat) (x : Word) : Prop := ∃j,j<n ∧ ∃ a : Fin 3,x=output (k+j)+BitVec.ofNat 64 (8*a.val)
def atPath (s : MachineState) (heap : Nat→Logical.Dig) : Nat → Nat → Nat → Prop
 | 0,_,_=>True
 | n+1,i,k=>authAt s k (heap (sibling i)) ∧ atPath s heap n (i/2) (k+1)

private theorem unique (k j : Nat) (a b : Fin 3) (bounds:k<38) (other:j<38)
    (eq:output k+BitVec.ofNat 64 (8*a.val)=output j+BitVec.ofNat 64 (8*b.val)) : k=j ∧ a=b := by
  have ha:=a.isLt;have hb:=b.isLt;have v:=congrArg BitVec.toNat eq
  simp only [output,←BitVec.ofNat_add,BitVec.toNat_ofNat] at v
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v
  exact ⟨by omega,Fin.ext (by omega)⟩

private theorem survive (s t : MachineState) (h : Nat→Logical.Dig) (k : Fin 38) (n i : Nat) (bound:i<2048)
    (haveHeap:livePath s h n i)
    (frame:∀x,(∀a:Fin 3,x≠output k+BitVec.ofNat 64 (8*a.val))→t.getMem x=s.getMem x) : livePath t h n i := by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>
    have hj:sibling i<2048:=by unfold sibling;split <;> omega
    have eq (b : Fin 3) : t.getMem (arena (sibling i)+BitVec.ofNat 64 (8*b.val))=s.getMem (arena (sibling i)+BitVec.ofNat 64 (8*b.val)):=
      frame _ (fun a=>(separate ⟨sibling i,hj⟩ k a b).symm)
    have w:t.getMem (arena (sibling i))=s.getMem (arena (sibling i)):=by simpa using eq 0
    refine ⟨?_,ih _ (by omega) haveHeap.2⟩
    have e1 : t.getMem (arena (sibling i)+8)=_:=eq 1
    have e2 : t.getMem (arena (sibling i)+16)=_:=eq 2
    unfold has;rw [w,e1,e2];exact haveHeap.1

/-- The signer copies exactly the n live siblings from the heap, advancing the public authentication
position by one and reading the parent index by RV32 shift in each iteration. -/
theorem copy_path (s : MachineState) (heap : Nat→Logical.Dig) (n i k : Nat) (width : 2 ^ n ≤ i ∧ i < 2 ^ (n + 1))
    (hs:i<2048) (slots:k+n≤38) (pc:s.pc=(if n=0 then 0x1898#64 else 0x184c#64))
    (regs:CopyRegisters s i k) (loaded:livePath s heap n i) :
    ∃t,Steps signImage s (19*n) (25*n) t ∧ t.pc=0x1898#64 ∧ CopyRegisters t 1 (k+n) ∧
      atPath t heap n i k ∧ (∀x,¬touches k n x→t.getMem x=s.getMem x) := by
  induction n generalizing s i k with
  | zero=>
    have i1:i=1:=by simp at width;omega
    subst i
    exact ⟨s,Steps.refl _,pc,regs,trivial,fun _ _=>rfl⟩
  | succ n ih=>
    let idx : Fin 2048:=⟨i,hs⟩
    let slotIndex : Fin 38:=⟨k,by omega⟩
    have si:sibling i<2048:=by unfold sibling;split <;> omega
    have entrance:s.pc=0x184c#64:=by simpa using pc
    obtain ⟨one,memory,branch,next,frame⟩:=write s idx slotIndex entrance regs _ loaded.1
    have nextWidth : 2 ^ n ≤ i / 2 ∧ i / 2 < 2 ^ (n + 1) :=by
      have lo:=width.1;have hi:=width.2
      rw [pow_succ 2 n] at lo;rw [pow_succ 2 (n+1)] at hi;omega
    have npc:(moved s).pc=(if n=0 then 0x1898#64 else 0x184c#64):=by
      rw [branch];change (if 3 < i then _ else _) = _;cases n with
      | zero=>have u:i<4:=width.2;rw [if_neg (by omega),if_pos rfl]
      | succ n=>have low:4≤2^(n+1+1):=Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 2≤n+1+1);rw [if_pos (by omega),if_neg (by omega)]
    obtain ⟨t,rest,ret,final,tail,fr⟩:=ih (moved s) (i/2) (k+1) nextWidth (by omega) (by omega) npc next (survive _ _ _ _ _ _ (by omega) loaded.2 frame)
    refine ⟨t,by simpa [Nat.mul_succ,Nat.add_comm] using one.trans rest,ret,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using final,⟨?_,tail⟩,?_⟩
    · have eq (a : Fin 3) : t.getMem (output k+BitVec.ofNat 64 (8*a.val))=(moved s).getMem (output k+BitVec.ofNat 64 (8*a.val)) := by
        apply fr; rintro ⟨j,hj,b,h⟩
        have e: k=k+1+j:=(unique _ _ a b (by omega) (by omega) h).1;omega
      have e0:t.getMem (output k)=(moved s).getMem (output k):=by simpa using eq 0
      have e1 : t.getMem (output k+8)=_:=eq 1
      have e2 : t.getMem (output k+16)=_:=eq 2
      unfold authAt;rw [e0,e1,e2];exact memory
    · intro x outside
      have new:¬ touches (k+1) n x:=by rintro ⟨j,hj,b,h⟩;exact outside ⟨j+1,by omega,b,by simpa only [show k+(j+1)=k+1+j by omega] using h⟩
      exact (fr _ new).trans (frame _ (fun a he=>outside ⟨0,by omega,a,by simpa using he⟩))

#print axioms copy_path
end ShrincsGolfCandidate.Caps2833.Signer.Heap
