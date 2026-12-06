import ShrincsGolfCandidate.Caps2833.Signer.Caller.AdvanceABI
import ShrincsGolfCandidate.Caps2833.Signer.Caller.Interface
import ShrincsGolfCandidate.Caps2833.Signer.TreeCall
import ShrincsGolfCandidate.Caps2833.Signer.UnrankCall

set_option Elab.async false

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.LayerPulse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
structure Start(s:MachineState)(sk:SecretKey)(p:Logical.Position)(k:Fin 4)(child:Dig):Prop where
 caller:Caller.Input s sk p k
 tables:Caller.Boot.Tables s p
 msg:GrindSetup.Message s child
 tweak:s.getReg .x18=Caller.word (36+256*k.val)
abbrev bill(r:Bool)(k:Fin 4):=35+1400000000+GrindSetup.cycles r k+23000
abbrev allowance(r:Bool)(k:Fin 4):=35+270000000+(77+42*GrindSetup.fuel r k+22000)
def Done(s t:MachineState)(sk:SecretKey)(p:Logical.Position)(k:Fin 4)(result:Dig × Option Opening):Prop:=
 ∃ before after ans a outer, Caller.Output s before sk p k ∧ Stage.Complete before after p k ans ∧
   ans.auth=a::outer ∧ result.1=ans.root ∧ GrindSetup.stop after t p k a outer result.2

theorem after_tree {s u t:MachineState}{sk:SecretKey}{p:Logical.Position}{k:Fin 4}{child:Dig}{ans:TreeResult}
    (st:Start s sk p k child)(call:Caller.Output s u sk p k)(tree:Stage.Complete u t p k ans):
    GrindSetup.Input t p k child ∧ t.getMem Caller.sp=if route p then 16#64 else 0#64:=by
  obtain ⟨pc,ptr,_,quota,bptr,c,rom,frame⟩:=Caller.reader_full st.caller.layer st.tables call tree st.msg st.tweak
  refine ⟨⟨pc,ptr,c,quota,bptr,rom⟩,?_⟩
  have keep:=frame (Caller.slot 0) (Caller.live_slot p k 0 (by decide)) (by decide)
  apply (keep.trans st.tables.routeOffset).trans
  cases route p <;>rfl

theorem run(stage:Stage.Run)(s:MachineState)(sk:SecretKey)(p:Logical.Position)(k:Fin 4)(child:Dig)
    (st:Start s sk p k child):
    SimRun signImage s (layerProgram sk p k child) (allowance (route p) k)
      (fun t result c=>Done s t sk p k result ∧ c.cycles≤bill (route p) k):=by
  obtain ⟨u,prep,call⟩:=Caller.run s sk p k st.caller
  let next(ans:TreeResult):OracleComp HashSpec (Dig × Option Opening):=
    match ans.auth with
    | []=>pure (ans.root,none)
    | a::os=>do
      let v←grindProgram p k child a os ans.paths ((params (route p) k.val).block*183) 0
      pure (ans.root,v)
  have both:=(Stage.tree_call stage u sk p k call.args).bind (ideal₂:=next) (m₂:=77+42*GrindSetup.fuel (route p) k+22000)
    (P₂:=fun _ _ _ t result fee=>Done s t sk p k result ∧ fee.cycles≤GrindSetup.cycles (route p) k+23000)
    (fun t ans fee ht _=>by
      obtain ⟨input,rb⟩:=after_tree st call ht.1
      cases eq:ans.auth with
      | nil=>
        have len:=ht.1.length
        rw [eq] at len
        have h:0<(params (route p) k.val).height:=by cases route p <;>fin_cases k <;>decide
        simp at len;omega
      | cons a os=>
        have small:=ht.1.bounded a (by simp [eq])
        have aa:a<2^128:=lt_trans small (by decide : MerkleSize<2^128)
        have g:=GrindSetup.run t p k a os ans.paths child aa input (eq ▸ ht.1.auth) ht.1.saved rb
        have mapped:=g.map (fun v=>(ans.root,v))
        rw [map_eq_bind_pure_comp] at mapped
        simp only [next,eq]
        apply mapped.conseq le_rfl
        rintro z out c ⟨v,⟨h,cf⟩,rfl⟩ _
        exact ⟨⟨u,t,ans,a,os,call,ht.1,eq,rfl,h⟩,cf⟩)
  apply (SimRun.steps_then prep both).conseq (by unfold allowance;omega)
  rintro t result c ⟨fc,⟨m,raw,a,b,tree,_,⟨post,cb⟩,_,rfl⟩,_,rfl⟩ _
  refine ⟨post,?_⟩
  have time:=tree.2
  change 35+(a.cycles+b.cycles)≤_
  unfold bill;omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.LayerPulse
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LayerPulse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
set_option autoImplicit false
theorem openingOK {s t:MachineState}{sk:SecretKey}{p:Logical.Position}{k:Fin 4}{raw:Dig}{o:Opening}
    (result:Done s t sk p k (raw,some o)):OpeningOK (route p) k o:=by
  obtain ⟨u,v,ans,a,os,_,tree,auth,_,h⟩:=result
  change GrindSetup.Hit v t p k a os o at h
  have count:=tree.length
  rw [auth,List.length_cons] at count
  refine ⟨h.chainSize,by rw [h.next];omega,h.chainRange,?_,?_⟩
  · intro j hj;apply tree.bounded;rw [auth,List.mem_cons];exact Or.inr (h.next ▸ hj)
  · rw [h.quotient]
    exact quotient_lt _ _ _ (tree.bounded a (by simp [auth])) (layerFacts _ _).1
#print axioms openingOK
end ShrincsGolfCandidate.Caps2833.Signer.LayerPulse
end
