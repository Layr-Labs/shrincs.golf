import ShrincsGolfCandidate.Caps2833.Signer.CapturePath

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open private later_misses nextRegion from ShrincsGolfCandidate.Caps2833.Signer.CapturePath

theorem capture_shape (l site lf ch n i v : Nat) (s : MachineState)
    (pr : Saving s (ChainModel.header l lf ch i) (.ofNat 64 site) (ChainModel.nodeOf v) ch (i+1) n)
    (hc : ch<23) (limit : i+n<70) (bound : v<Logical.ChainSize) :
    SimRun signImage s (chainProgram l site lf ch n i v) (30*n) (fun t ans c=>
      SavePost s t ch (i+1) n (.ofNat 64 site) ans c ∧ ans.path.head?=some v ∧ ans.last<Logical.ChainSize ∧ ans.path.length=n+1 ∧ ∀ x∈ans.path,x<Logical.ChainSize) := by
  induction n generalizing i v s with
  | zero=>
    rw [chainProgram]
    apply (SimRun.of_steps_val (⟨v,[v]⟩ : ChainResult) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro t val c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.pc,pr.nodeAt,pr.toSavingFrame,RegsPreserved.refl _ _,fun _ _ _=>rfl,trivial,rfl⟩,rfl,bound,rfl,by simpa using bound⟩
  | succ n ih=>
    have hpc:s.pc=0x24c0#64:=by simpa using pr.pc
    have hash:=saved_chain_round s hpc pr.stack pr.divisor pr.res pr.enabled ch (i+1) hc (by omega) pr.pointer
    rw [saving_query pr,ChainModel.logical_query] at hash
    let cont (ans : BitVec 256) := do
      let tail ← chainProgram l site lf ch n (i+1) (Logical.project 113 ans)
      pure (⟨tail.last,v::tail.path⟩ : ChainResult)
    have full:=hash.bind (m₂:=30*n) (ideal₂:=cont)
      (P₂:=fun t raw _ u val z=>∃tail : ChainResult,val=⟨tail.last,v::tail.path⟩ ∧
        SavePost t u ch (i+1+1) n (.ofNat 64 site) tail z ∧ tail.path.head?=some (Logical.project 113 raw) ∧ tail.last<Logical.ChainSize ∧ tail.path.length=n+1 ∧ ∀ x∈tail.path,x<Logical.ChainSize)
      (fun t raw c h _=>by
        obtain ⟨rfl,mem,rfl⟩:=h
        have step:=saved_invariant s raw pr hc (by omega) (by omega)
        rw [ChainModel.header_next,ChainModel.triple_node] at step
        have tailRun:=ih (i+1) (Logical.project 113 raw) _ step (by omega) (Logical.project_lt 113 raw)
        have mapped:=tailRun.map (fun x : ChainResult=>(⟨x.last,v::x.path⟩ : ChainResult))
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ans z ⟨tail,⟨pr',head,bound',len',canonical⟩,rfl⟩ _
        exact ⟨tail,rfl,pr',head,bound',len',canonical⟩)
    rw [chainProgram]
    apply full.conseq (by omega)
    rintro t ans z ⟨u,raw,c1,c2,⟨rfl,mem,rfl⟩,_,⟨tail,rfl,⟨p,node,fr,regs,ke,values,rfl⟩,head,bound',len',canonical⟩,_,rfl⟩ _
    have same (k : Fin 3) : t.getMem (location ch (i+1) k)=(savedAdvance s raw).getMem (location ch (i+1) k) := by
      apply ke
      · left;unfold location
        have h:=(tap_span ch (i+1) hc (by omega) k).2
        have e:sp.toNat<destination.toNat := by decide
        omega
      · exact later_misses ch (i+1) n hc (by omega) k
    have here : atNode t ch (i+1)=ChainModel.nodeOf (Logical.project 113 raw) := by
      rw [←ChainModel.triple_node]
      unfold atNode
      have h0:=same 0
      have h1:=same 1
      have h2:=same 2
      have v0:t.getMem (tap ch (i+1))=(savedAdvance s raw).getMem (tap ch (i+1)):=by simpa [location] using h0
      rw [v0,show t.getMem (tap ch (i+1)+8)=_ from h1,show t.getMem (tap ch (i+1)+16)=_ from h2]
      exact mem
    refine ⟨⟨p,node,fr,fun r h=>(regs r h).trans ((saved_regs s raw r).trans (advance_registers s raw r h)),?_,?_,?_⟩,rfl,bound',by simp [len'],by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro bound canonical⟩
    · intro x outside no
      have h:=(not_or.mp (fun h=>no ((nextRegion ..).2 h)))
      have d0:x≠tap ch (i+1):=fun eq=>h.1 ⟨0,by simpa [location] using eq⟩
      have d1:x≠tap ch (i+1)+8:=fun eq=>h.1 ⟨1,eq⟩
      have d2:x≠tap ch (i+1)+16:=fun eq=>h.1 ⟨2,eq⟩
      exact (ke x outside h.2).trans ((saved_outside s raw ch (i+1) hc (by omega)
        pr.pointer pr.enabled pr.stack pr.divisor pr.res x d0 d1 d2).trans (advance_frame s raw pr.stack x outside))
    · cases form:tail.path with
      | nil=>simp [form] at head
      | cons a xs=>simp [form] at head;subst a;simpa only [List.tail_cons,form,stored] using And.intro here (show stored t ch (i+1+1) xs from by simpa [form] using values)
    · simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#check capture_shape
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
