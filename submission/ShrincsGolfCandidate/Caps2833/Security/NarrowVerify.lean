import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec OracleComp.EvalDist Verify F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def ReadWithin {A B:Type} (h:Hash) (a:OracleComp HashSpec A) (b:OracleComp HashSpec B):Prop:=
 ∀q∈SecretRead.reads h a,q∈SecretRead.reads h b

theorem ReadWithin.trans {A B C:Type} {h:Hash} {a:OracleComp HashSpec A} {b:OracleComp HashSpec B} {c:OracleComp HashSpec C}
 (ab:ReadWithin h a b) (bc:ReadWithin h b c):ReadWithin h a c:=fun q m=>bc q (ab q m)

private theorem before_some {A B:Type} (h:Hash) (a:OracleComp HashSpec (Option A)) (k:A→OracleComp HashSpec (Option B)):
 ReadWithin h a (HtOracle.bindSome a k):=by intro q mem;rw [HtOracle.bindSome,trace_bind];exact List.mem_append.mpr (Or.inl mem)

private theorem after_some {A B:Type} (h:Hash) (a:OracleComp HashSpec (Option A)) (k:A→OracleComp HashSpec (Option B)) (v:A)
 (step:evalWithAnswerFn h a=some v):ReadWithin h (k v) (HtOracle.bindSome a k):=by
 intro q mem;rw [HtOracle.bindSome,trace_bind,step];exact List.mem_append.mpr (Or.inr mem)

theorem ht_four (h:Hash) (p:Position) (forest:Dig) (ht:HT) (root:Dig) (got:evalWithAnswerFn h (HtOracle.verify p forest ht)=some root)
 (l:Fin 4):∃child parent,evalWithAnswerFn h (HtOracle.opening p l child (ht.atLayer l.val))=some parent ∧
 ReadWithin h (HtOracle.opening p l child (ht.atLayer l.val)) (HtOracle.verify p forest ht):=by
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
       fin_cases l
       · exact ⟨forest,ra,ha,aIn⟩
       · exact ⟨ra,rb,hb,bIn⟩
       · exact ⟨rb,rc,hc,cIn⟩
       · exact ⟨rc,root,got,dIn⟩

theorem verifier_openings (h:Hash) (pk:PublicKey) (msg:Message) (raw:Wire.Raw)
    (accepted:evalWithAnswerFn h (OracleProgram.program pk msg raw)=true):
    ∃f root,evalWithAnswerFn h (Forest.verifyForestM raw msg)=some f ∧
    evalWithAnswerFn h (HtOracle.verify f.decoded.position f.claim (htNodes f.decoded.route f.material))=some root ∧
    ∀l:Fin 4,∃child parent,
      let m:=HtOracle.opening f.decoded.position l child ((htNodes f.decoded.route f.material).atLayer l.val)
      evalWithAnswerFn h m=some parent ∧ ReadWithin h m (OracleProgram.program pk msg raw):=by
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
     refine ⟨f,root,rfl,rval,?_⟩
     have htIn:ReadWithin h sub (OracleProgram.program pk msg raw):=by
       intro q mem
       rw [OracleProgram.program,trace_bind,fval]
       apply List.mem_append.mpr;right
       rw [trace_bind]
       exact List.mem_append.mpr (Or.inl mem)
     intro l
     obtain ⟨child,parent,ret,m⟩:=ht_four h _ _ _ root rval l
     exact ⟨child,parent,ret,m.trans htIn⟩

#print axioms ht_four
#print axioms verifier_openings
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
