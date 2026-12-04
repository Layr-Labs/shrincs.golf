import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperStable
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperRound
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

def calls (l:Fin 4) (lo hi:Word) : Nat → Nat
  | 0 => 0
  | n+1 => calls l lo hi n+if h:n<htL l then extractDigit l lo hi ⟨n,h⟩ else 0

def ends (ans:Tape) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word) (j:Fin (htL l)) : Node129 :=
  let d:=extractDigit l lo hi j
  VerifyUpperChain.chainOn ans (index+calls l lo hi j.val) l.val leaf j.val tree (htW l-1-d) (p.nodes (nix j)) d

structure Summary (s t:MachineState) (ans:Tape) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat)
    (tree lo hi:Word) (n:Nat) : Prop where
  pc : t.pc=if n=htL l then 0x1e0c else 0x1d70
  jr : t.getReg .x14=W n
  inputs : Inputs t p l leaf tree lo hi
  values : ∀ j:Fin (htL l),j.val<n → endpoint t j.val (ends ans index p l leaf tree lo hi j)
  regs : ∀ r,keep r=true → t.getReg r=s.getReg r
  mem : ∀ a,Outside a → t.getMem a=s.getMem a

theorem chains_run (ans:Tape) (index:Nat) (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word)
    (leafSmall:leaf<1024) (input:Inputs s p l leaf tree lo hi) (pc:s.pc=0x1d70) (zero:s.getReg .x14=0)
    (n:Nat) (limit:n≤htL l) :
    ∃ ns cs t,Trace Images.verifyImage ans index s ns cs (calls l lo hi n) (calls l lo hi n) t ∧
      ns≤28*n+17*calls l lo hi n ∧ cs≤28*n+146*calls l lo hi n ∧ Summary s t ans index p l leaf tree lo hi n := by
  induction n with
  | zero =>
    have nz : 0≠htL l := (by decide +kernel : ∀ l:Fin 4,0≠htL l) l
    exact ⟨0,0,s,Trace.empty index s,by simp [calls],by simp [calls],⟨pc.trans (if_neg nz).symm,zero,input,
      fun j h=>by omega,fun r _=>rfl,fun a _=>rfl⟩⟩
  | succ n ih =>
    have small : n<htL l := by omega
    let i:Fin (htL l):=⟨n,small⟩
    obtain ⟨nk,ck,u,prior,nkB,ckB,ui⟩:=ih (by omega)
    have up:u.pc=0x1d70:=ui.pc.trans (if_neg (by omega))
    obtain ⟨ne,ce,t,round,nb,cb,post⟩:=VerifyUpperRound.run ans (index+calls l lo hi n) u p l i leaf
      leafSmall tree lo hi ui.inputs.regs up ui.jr (ui.inputs.digits i) (ui.inputs.nodes i)
    have equation : calls l lo hi (n+1)=calls l lo hi n+extractDigit l lo hi i := by simp [calls,i,small]
    have tr:=prior.trans round
    have values (j:Fin (htL l)) (hj:j.val<n+1) : endpoint t j.val (ends ans index p l leaf tree lo hi j) := by
      by_cases eq:j=i
      · subst j;exact post.endAt
      · have neq : j.val≠n := fun h=>eq (Fin.ext h)
        have different : j22 j≠j22 i := fun h=>eq (Fin.ext (congrArg (fun t:Fin 22=>t.val) h))
        exact post.other different (ui.values j (by omega))
    refine ⟨ne+nk,ck+ce,t,?_,?_,?_,⟨post.pc,post.jr,post.inputs ui.inputs,values,
      fun r hr=>(post.regs r hr).trans (ui.regs r hr),fun a ha=>(post.outside a ha).trans (ui.mem a ha)⟩⟩
    · rw [equation];exact tr
    · change ne≤28+17*extractDigit l lo hi i at nb
      rw [equation];omega
    · change ce≤28+146*extractDigit l lo hi i at cb
      rw [equation];omega

private theorem sum_calls (l:Fin 4) (lo hi:Word) (n:Nat) :
    calls l lo hi n=∑ k ∈ Finset.range n, (if h:k<htL l then extractDigit l lo hi ⟨k,h⟩ else 0) := by
  induction n with
  | zero => simp [calls]
  | succ n ih => rw [calls,ih,Finset.sum_range_succ]

theorem total (l:Fin 4) (lo hi:Word) (accept:wotsAccept l lo hi=true) :
    calls l lo hi (htL l)=htTargetSum l := by
  have sum:digitSum l lo hi=htTargetSum l := by simpa [wotsAccept] using (Bool.and_eq_true_iff.mp accept).2
  rw [sum_calls,←sum,digitSum,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i mem
  simp [i.isLt]

end ShrincsGolfCandidate.Sparse2928.VerifyUpperGather
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperGather.chains_run
