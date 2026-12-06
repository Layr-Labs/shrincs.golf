import ShrincsGolfCandidate.Caps2833.Security.NarrowEdges

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec OracleComp.EvalDist Verify F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

open private before_some after_some from ShrincsGolfCandidate.Caps2833.Security.NarrowVerify in
theorem four_joined (h:Hash) (p:Position) (forest:Dig) (ht:HT) (root:Dig) (got:evalWithAnswerFn h (HtOracle.verify p forest ht)=some root):
   ∃ins outs:Fin 4→Dig,ins 0=forest ∧ outs 0=ins 1 ∧ outs 1=ins 2 ∧ outs 2=ins 3 ∧ outs 3=root ∧
   ∀l:Fin 4,evalWithAnswerFn h (HtOracle.opening p l (ins l) (ht.atLayer l.val))=some (outs l) ∧
      ReadWithin h (HtOracle.opening p l (ins l) (ht.atLayer l.val)) (HtOracle.verify p forest ht):=by
 let a:=HtOracle.opening p 0 forest ht.o0
 let b:=fun child=>HtOracle.opening p 1 child ht.o1
 let c:=fun child=>HtOracle.opening p 2 child ht.o2
 let d:=fun child=>HtOracle.opening p 3 child ht.o3
 let restC:=fun child=>HtOracle.bindSome (c child) d
 let restB:=fun child=>HtOracle.bindSome (b child) restC
 change evalWithAnswerFn h (HtOracle.bindSome a restB)=some root at got
 cases ha:evalWithAnswerFn h a with
 | none=>simp only [HtOracle.eval_bindSome,ha,Option.bind_none] at got;contradiction
 | some ra=>
   have aIn:=before_some h a restB
   have bOn:=after_some h a restB ra ha
   rw [HtOracle.eval_bindSome,ha,Option.bind_some] at got
   change evalWithAnswerFn h (HtOracle.bindSome (b ra) restC)=some root at got
   cases hb:evalWithAnswerFn h (b ra) with
   | none=>simp only [HtOracle.eval_bindSome,hb,Option.bind_none] at got;contradiction
   | some rb=>
     have bIn:=(before_some h (b ra) restC).trans bOn
     have cOn:=(after_some h (b ra) restC rb hb).trans bOn
     rw [HtOracle.eval_bindSome,hb,Option.bind_some] at got
     change evalWithAnswerFn h (HtOracle.bindSome (c rb) d)=some root at got
     cases hc:evalWithAnswerFn h (c rb) with
     | none=>simp only [HtOracle.eval_bindSome,hc,Option.bind_none] at got;contradiction
     | some rc=>
       have cIn:=(before_some h (c rb) d).trans cOn
       have dIn:=(after_some h (c rb) d rc hc).trans cOn
       rw [HtOracle.eval_bindSome,hc,Option.bind_some] at got
       let ins (i:Fin 4):=match i.val with | 0=>forest | 1=>ra | 2=>rb | _=>rc
       let outs (i:Fin 4):=match i.val with | 0=>ra | 1=>rb | 2=>rc | _=>root
       refine ⟨ins,outs,rfl,rfl,rfl,rfl,rfl,?_⟩
       intro l
       fin_cases l
       · exact ⟨ha,aIn⟩
       · exact ⟨hb,bIn⟩
       · exact ⟨hc,cIn⟩
       · exact ⟨got,dIn⟩

theorem accepted_joined (h:Hash) (pk:PublicKey) (msg:Message) (raw:Wire.Raw)
    (accepted:evalWithAnswerFn h (OracleProgram.program pk msg raw)=true):
    ∃(f:Forest.Verified)(ins outs:Fin 4→Dig),evalWithAnswerFn h (Forest.verifyForestM raw msg)=some f ∧
    ins 0=f.claim ∧ outs 0=ins 1 ∧ outs 1=ins 2 ∧ outs 2=ins 3 ∧ BitVec.ofNat 128 (project 112 (outs 3))=pk ∧
    ∀l:Fin 4,let m:=HtOracle.opening f.decoded.position l (ins l) ((htNodes f.decoded.route f.material).atLayer l.val)
      evalWithAnswerFn h m=some (outs l) ∧ ReadWithin h m (OracleProgram.program pk msg raw):=by
 unfold OracleProgram.program at accepted
 rw [evalWithAnswerFn_bind] at accepted
 cases fval:evalWithAnswerFn h (Forest.verifyForestM raw msg) with
 | none=>simp only [fval,evalWithAnswerFn_pure] at accepted;contradiction
 | some f=>
   simp only [fval,evalWithAnswerFn_bind] at accepted
   let sub:=HtOracle.verify f.decoded.position f.claim (htNodes f.decoded.route f.material)
   cases rval:evalWithAnswerFn h sub with
   | none=>
     dsimp only [sub] at rval
     simp only [rval,evalWithAnswerFn_pure] at accepted
     contradiction
   | some root=>
     have key:BitVec.ofNat 128 (project 112 root)=pk:=by
       dsimp only [sub] at rval
       simpa only [rval,evalWithAnswerFn_pure,beq_iff_eq] using accepted
     obtain ⟨ins,outs,first,a,b,c,last,steps⟩:=four_joined h _ _ _ root rval
     refine ⟨f,ins,outs,rfl,first,a,b,c,last.symm ▸ key,?_⟩
     have htIn:ReadWithin h sub (OracleProgram.program pk msg raw):=by
       intro q mem
       rw [OracleProgram.program,trace_bind,fval]
       apply List.mem_append.mpr;right
       rw [trace_bind]
       exact List.mem_append.mpr (Or.inl mem)
     intro l
     exact ⟨(steps l).1,((steps l).2).trans htIn⟩

#print axioms accepted_joined
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
