import ShrincsGolfCandidate.Caps2833.Signer.TreeHash
import ShrincsGolfCandidate.Caps2833.Signer.TreeHash

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev beforeHash (s : MachineState) := b1740 (b1710 (b16e0 s))
abbrev answer (s : MachineState) (raw : Logical.Dig) := writeHash (beforeHash s) raw
abbrev finalState (s : MachineState) (raw : Logical.Dig) := placed (b1760 (answer s raw))
def scratchOutside (x : Word) : Prop := x.toNat < 0xdffda8 ∨ 0xdffe08 ≤ x.toNat

private theorem answerBuffer (s : MachineState) (stack : s.getReg .x2=sp) :
    (beforeHash s).getReg .x12=dst := by change s.getReg .x2+24#64=dst;rw [stack];rfl

theorem hash_frame (s : MachineState) (raw : Logical.Dig) (stack : s.getReg .x2=sp)
    (x : Word) (out:scratchOutside x) : (answer s raw).getMem x=s.getMem x := by
  have f1 (u : MachineState) (sp0 : u.getReg .x2=sp) : (b1710 u).getMem x=u.getMem x := by
    change memEval u b1710Sym.res.st.mem x=_
    apply memEval_eq_of_ne;intro e he
    simp only [b1710Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,sp0];intro h;rw [h] at out;exact absurd out (by unfold scratchOutside;decide)
  have f2 (u : MachineState) (sp0 : u.getReg .x2=sp) : (b1740 u).getMem x=u.getMem x := by
    change memEval u b1740Sym.res.st.mem x=_
    apply memEval_eq_of_ne;intro e he
    simp only [b1740Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,sp0];intro h;rw [h] at out;exact absurd out (by unfold scratchOutside;decide)
  have no:(beforeHash s).getMem x=s.getMem x:=(f2 (b1710 (b16e0 s)) stack).trans (f1 (b16e0 s) stack)
  apply (writeHash_getMem_ne _ _ _ ?_ ?_ ?_ ?_).trans no
  all_goals rw [answerBuffer _ stack];rintro rfl;exact absurd out (by unfold scratchOutside;decide)

structure Fixed (s : MachineState) (tree : Nat) : Prop where
  stack : s.getReg .x2=sp
  stride : s.getReg .x17=24#64
  pool : s.getReg .x6=0x20000#64
  site : s.getReg .x19=BitVec.ofNat 64 tree
  root : s.getReg .x20=rootBuffer
  modulus : s.getReg .x7=36079#64
  factor : s.getReg .x28=22193#64

theorem merge_round (s : MachineState) (pc:s.pc=0x16e0#64) (l level j tree : Nat)
    (fixed:Fixed s tree) (idx : Fin 2047) (out : Fin 2048)
    (k:s.getReg .x24=BitVec.ofNat 64 idx.val) (p:s.getReg .x31=BitVec.ofNat 64 out.val)
    (hd:s.getReg .x25=BitVec.ofNat 64 (32+256*l+4096*level+65536*j)) (left right : Logical.Dig)
    (ha:has s idx.val left) (hb:has s (idx.val+1) right) :
    SimRun signImage s (qQuery (Logical.mergeQuery l level j tree (Logical.project 112 left) (Logical.project 112 right))) 63
      (fun t raw z=>t=finalState s raw ∧ has t out.val raw ∧
        (∀x,scratchOutside x→(∀i:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*i.val))→
          checkOutside out.val x→t.getMem x=s.getMem x) ∧
        t.pc=(if s.getReg .x21+0xffffffffffffffff#64=0#64 then 0x17dc#64 else 0x16e0#64) ∧
        z=⟨63,83+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have q:=hash_pair s pc fixed.stack idx k fixed.stride fixed.pool l level j tree left right hd fixed.site ha hb
  apply q.then_steps_var (M:=31)
  rintro t raw z ⟨rfl,atCopy,rfl⟩ _
  let u:=answer s raw
  have reg (r : Reg) : u.getReg r=(beforeHash s).getReg r:=writeHash_getReg _ _ _
  have ru:rawAt u dst raw:=raw_sha _ raw (answerBuffer _ fixed.stack)
  obtain ⟨cp,begin,ptr,words,mem⟩:=deposit u atCopy ((reg _).trans fixed.stack) ((reg _).trans fixed.root)
    out ((reg _).trans p) ((reg _).trans fixed.stride) ((reg _).trans fixed.pool) raw ru
  have r20:(b1760 u).getReg .x20=rootBuffer:=(reg .x20).trans fixed.root
  have r7:(b1760 u).getReg .x7=36079#64:=(reg .x7).trans fixed.modulus
  have r28:(b1760 u).getReg .x28=22193#64:=(reg .x28).trans fixed.factor
  obtain ⟨pr,node,other,br,_⟩:=place (b1760 u) begin out ptr r20 r7 r28 raw words
  have ctr:(b1760 u).getReg .x21=s.getReg .x21:=reg .x21
  refine ⟨31,46,_,by decide,cp.trans pr,rfl,node,?_,?_,rfl⟩
  · intro x outside dest other'
    exact (other x other').trans ((mem x dest).trans (hash_frame _ _ fixed.stack _ outside))
  · simpa only [ctr] using br

#check merge_round
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
