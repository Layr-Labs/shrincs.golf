import ShrincsGolfCandidate.Caps2833.Security.NarrowAccepted
import ShrincsGolfCandidate.Caps2833.Security.ForestFixed
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Security.ReadWalk
import ShrincsGolfCandidate.Caps2833.Security.WotsFresh
import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead
import ShrincsGolfCandidate.Caps2833.Security.CoinTable
import ShrincsGolfCandidate.Caps2833.Security.SaltCache
import ShrincsGolfCandidate.Caps2833.Security.Measured

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify F5Caps2833
open OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance vertexDecEq : DecidableEq Vertex := Classical.decEq _

variable {E:Finset Query} {t:Table Vertex} {base:Words E} {kind:Query→Form} {s:Cache Vertex}
local notation "plant" => schemeHash E (familyAt t) (publicAt t) base
local notation "seeds" => labelStart (familyAt t)
local notation "key" => BitVec.ofNat 128 (project 112 (publicAt t keySite))

def LayerEvidence (h:Hash) (start:StartFn) (seen:Record Vertex) (p:Position) (l:Fin 4) (child root:Dig) (o:Opening) : Prop :=
  ∃v,OpeningBinding.view h p l child o=some v ∧
     answerAt h p l child o.counter=some (v.carry,v.rank) ∧ v.rank<(params (route p) l.val).words ∧
     v.siblings=(o.quotient*(params (route p) l.val).divisor+v.carry)::o.outer ∧
     v.siblings=authWith h start p l ∧
     o.chains=endpoints h start (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank) ∧
     CutsRead p l v.rank seen ∧ root=rootAt h start p l

private theorem same_key_reads (h:Hash) (a b:PublicKey) (msg:Message) (raw:Wire.Raw):
    SecretRead.reads h (OracleProgram.program a msg raw)=SecretRead.reads h (OracleProgram.program b msg raw):=by
 unfold OracleProgram.program
 rw [trace_bind,trace_bind]
 cases evalWithAnswerFn h (Forest.verifyForestM raw msg) with
 | none=>rfl
 | some f=>
   apply congrArg (SecretRead.reads h (Forest.verifyForestM raw msg) ++ ·)
   dsimp only
   rw [trace_bind,trace_bind]
   cases evalWithAnswerFn h (HtOracle.verify f.decoded.position f.claim (htNodes f.decoded.route f.material)) <;>rfl

structure Verification (h:Hash) (start:StartFn) (seen:Record Vertex) (msg:Message) (raw:Wire.Raw)
    (f:Forest.Verified) (ins outs:Fin 4→Dig) : Prop where
 forest : evalWithAnswerFn h (Forest.verifyForestM raw msg)=some f
 routeMatch : f.decoded.route=route f.decoded.position
 material : Wire.decode f.decoded.route raw=some f.material
 input : ins 0=f.claim
 joins : outs 0=ins 1 ∧ outs 1=ins 2 ∧ outs 2=ins 3
 top : LayerEvidence h start seen f.decoded.position 3 (ins 3) (outs 3) ((htNodes f.decoded.route f.material).atLayer 3)
 layer : ∀l:Fin 4,project 112 (outs l)=project 112 (rootAt h start f.decoded.position l) →
     LayerEvidence h start seen f.decoded.position l (ins l) (outs l) ((htNodes f.decoded.route f.material).atLayer l.val)
 trace : ∀pk l,ReadWithin h (HtOracle.opening f.decoded.position l (ins l) ((htNodes f.decoded.route f.material).atLayer l.val))
      (OracleProgram.program pk msg raw)

/-- At the actual planted public key the top layer is always authenticated.
Each remaining layer needs only its projected parent, with all four ordered
inputs and outputs tied to one concrete successful verifier transcript. -/
theorem CleanHt.verification (clean:CleanHt E t base kind s) (msg:Message) (raw:Wire.Raw)
    (positive:evalWithAnswerFn plant (OracleProgram.program key msg raw)=true)
    (cache:∀q∈SecretRead.reads plant (OracleProgram.program key msg raw),s.memo q=some (plant q)):
    ∃f ins outs,Verification plant seeds s.seen msg raw f ins outs:=by
 obtain ⟨f,ins,outs,forest,first,h0,h1,h2,last,layers⟩:=accepted_joined plant key msg raw positive
 have logical:Forest.verifyForest plant raw msg=some f:=(Forest.verifyForest_eval plant raw msg).symm.trans forest
 obtain ⟨rt,md⟩:=Forest.verifyForest_valid plant raw msg f logical
 have routeMatch:f.decoded.route=route f.decoded.position:=rt
 have vk:∀l:Fin 4,project 112 (outs l)=project 112 (rootAt plant seeds f.decoded.position l) →
      LayerEvidence plant seeds s.seen f.decoded.position l (ins l) (outs l) ((htNodes f.decoded.route f.material).atLayer l.val):=by
   intro l projected
   obtain ⟨evaluated,included⟩:=layers l
   have shape:=decoded_shape f.decoded.route f.material l (Wire.valid_decode md)
   have ok:OpeningShape (route f.decoded.position) l ((htNodes f.decoded.route f.material).atLayer l.val):=
     routeMatch ▸ shape
   exact clean.layer f.decoded.position l (ins l) (outs l) _ ok evaluated (fun q mem=>cache q (included q mem)) projected
 have top:rootAt plant seeds f.decoded.position 3=publicAt t keySite:=scheme_root E clean.all (familyAt t) (publicAt t) base f.decoded.position 3
 have upper (u:Dig):project 112 u<2^128:=(project_lt 112 u).trans_le (by decide : MerkleSize≤2^128)
 have eq:project 112 (outs 3)=project 112 (publicAt t keySite):=by
   have h:=congrArg BitVec.toNat last
   simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper _)] using h
 refine ⟨f,ins,outs,forest,routeMatch,md,first,⟨h0,h1,h2⟩,vk 3 (by rw [top];exact eq),vk,?_⟩
 intro pk l q seen;rw [same_key_reads plant pk key];exact (layers l).2 q seen

/-- Clean monitor executions of the actual positive verifier yield the full
authentication evidence at its returned cache, including historical SHA reads. -/
theorem verifier_terminal (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
    (paired:Query→Bool) (kind:Query→Form) (kindAt:∀q,forestKind ((address q).1.toNat%256)=false→kind q=htKind q)
    (msg:Message) (raw:Wire.Raw) (s:Cache Vertex)
    (correct:s.Correct t (schemeHash E (familyAt t) (publicAt t) base))
    (old:Origins t decodePublic kind (paddedHash (extend E ∅ base)) s)
    (z:(Bool×Cache Vertex)×(Record Vertex×Bool))
    (got:z∈support ((simulateQ (fixedMonitor t (paddedHash (extend E ∅ base)))
     (walk paired decodePublic kind (OracleProgram.program (BitVec.ofNat 128 (project 112 (publicAt t keySite))) msg raw) s)).run (s.seen,false)))
    (clean:z.2.2=false) (positive:z.1.1=true):
    ∃f ins outs,Verification (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) z.1.2.seen msg raw f ins outs:=by
 let h:=schemeHash E (familyAt t) (publicAt t) base
 let pk:=BitVec.ofNat 128 (project 112 (publicAt t keySite))
 let prog:=OracleProgram.program pk msg raw
 let back:=extend E ∅ base
 have eq:=hash_every E all t base
 have ok:s.Correct t (canonical t decodePublic back):=eq.symm ▸ correct
 obtain ⟨orig,_,reads⟩:=traced t (paddedHash back) paired decodePublic kind prog s ok old z got clean
 have result:=(walk_clean t (paddedHash back) paired decodePublic kind prog s ok z got clean).1
 change z.1.1=evalWithAnswerFn (canonical t decodePublic back) prog at result
 change ∀q∈SecretRead.reads (canonical t decodePublic back) prog,z.1.2.memo q=some (canonical t decodePublic back q) at reads
 rw [eq] at result reads
 exact (CleanHt.mk all orig kindAt).verification msg raw (result.symm.trans positive) reads

#print axioms CleanHt.verification
#print axioms verifier_terminal
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords Verify F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem dig_header (l lf tree counter:Nat) (child:Dig) (hl:l<16) (hf:lf<4096) (ht:tree<2^64) (hc:counter<2^40):
   (digestQuery l lf tree counter child).2.toNat=36+256*l+4096*lf+2^24*counter+2^64*tree+2^128*child.toNat:=by
 have ch:=child.isLt
 change (BitVec.ofNat 512 ((36+256*l+4096*lf+2^24*counter)%2^64+2^64*(tree%2^64)+2^128*child.toNat)).toNat=_
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega:36+256*l+4096*lf+2^24*counter<2^64),Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (by omega)]

/-- One complete 512-bit digest request determines one honest target site
and one counter, in addition to the complete 256-bit child digest. -/
theorem digest_fields (p p':Position) (l l':Fin 4) (c c':Nat) (x x':Dig) (hc:c<2^40) (hc':c'<2^40)
    (same:digestQuery l.val (leafId p l) (treeId p l) c x=digestQuery l'.val (leafId p' l') (treeId p' l') c' x'):
    l=l' ∧ leafId p l=leafId p' l' ∧ treeId p l=treeId p' l' ∧ c=c' ∧ x=x':=by
 have eq:=congrArg (fun q:Query=>q.2.toNat) same
 have hl:=l.isLt;have hl':=l'.isLt;have bl:=(real_bounds p l).2.1;have br:=(real_bounds p' l').2.1
 have tl:=(real_bounds p l).2.2;have tr:=(real_bounds p' l').2.2
 rw [dig_header _ _ _ _ _ (by omega) bl tl hc,dig_header _ _ _ _ _ (by omega) br tr hc'] at eq
 exact ⟨Fin.ext (by omega),by omega,by omega,by omega,BitVec.toNat_inj.mp (by omega)⟩

theorem decoded_counter (r:Bool) (m:Wire.Material) (l:Fin 4) (ok:Wire.Valid r m):
    ((htNodes r m).atLayer l.val).counter<2^40:=by
 rw [ByteBinding.atLayer]
 have sum:=ok.2.2.2
 change m.counters (reverseFour l)<2^40
 cases r <;>fin_cases l <;>simp only [Wire.coarse,Wire.bucket,Wire.Simplex.sum4,reverseFour] at sum ⊢
 all_goals first|change m.counters 0<2^40;omega|change m.counters 1<2^40;omega|change m.counters 2<2^40;omega|change m.counters 3<2^40;omega

def layerWire (p:Position) (l:Fin 4) (child:Dig) (i:Nat):Query:=digestQuery l.val (leafId p l) (treeId p l) i child

theorem LayerEvidence.query_mem {h:Hash} {start:StartFn} {seen:Record Vertex} {p:Position} {l:Fin 4} {child root:Dig} {o:Opening}
    (ev:LayerEvidence h start seen p l child root o):
    layerWire p l child o.counter∈SecretRead.reads h (HtOracle.opening p l child o):=by
 obtain ⟨v,hv,_⟩:=ev
 rw [opening_segments h p l child o v hv];exact List.mem_cons_self ..

structure IssuedCell (h:Hash) (start:StartFn) (p:Position) (l:Fin 4) (child:Dig) (o:Opening) (rank:Nat) : Prop where
 signed : signOpening h start p l child=some o
 answer : ∃carry,answerAt h p l child o.counter=some (carry,rank)

theorem signed_iff_rank {h:Hash} {start:StartFn} {p:Position} {l:Fin 4} {child:Dig} {o:Opening}
    (signed:signOpening h start p l child=some o):∃rank,IssuedCell h start p l child o rank:=by
 obtain ⟨a,xs,_,cell⟩:=WotsInputs.signed_cell h start p l child o signed
 cases eq:answerAt h p l child o.counter with
 | none=>simp only [atCounter,eq,Option.bind_none] at cell;contradiction
 | some cr=>exact ⟨cr.2,signed,cr.1,by cases cr;exact eq⟩

/-- An accepted opening at a site with an issued opening of one rank has the
same child and byte representation, or an attained fresh digest comparison. -/
theorem LayerEvidence.one_cell {h:Hash} {start:StartFn} {t:Table Vertex} {seen:Record Vertex} {log:List Served}
    (ledger:DisclosureState t log seen) {p:Position} {l:Fin 4} {child root:Dig} {o:Opening}
    (ev:LayerEvidence h start seen p l child root o) (room:o.counter<2^40)
    {realChild:Dig} {honest:Opening} {honestRank:Nat} (issued:IssuedCell h start p l realChild honest honestRank)
    (unique:∀a∈log,a.sameSite p l→a.rank=honestRank):
    (child=realChild ∧ o=honest) ∨ ∃target xs,authWith h start p l=target::xs ∧
       WotsFresh.threat h (layerWire p l realChild) (params (route p) l.val) target (layerWire p l child o.counter):=by
 obtain ⟨v,hv,read,valid,sibs,auth,cuts,visible,_⟩:=ev
 obtain ⟨a,xs,path,cell⟩:=WotsInputs.signed_cell h start p l realChild honest issued.signed
 obtain ⟨carry,realRead⟩:=issued.answer
 let z:=params (route p) l.val
 have re:=Wots.readRank_exact z _ carry honestRank (layerFacts _ _).2.1 realRead
 have rem:carry=a%z.divisor:=by
   by_contra different
   simp only [atCounter,realRead,Option.bind_some] at cell
   change (if carry≠a%z.divisor then none else _) = some honest at cell
   rw [if_pos different] at cell;contradiction
 let orig:=layerWire p l realChild honest.counter
 let q:=layerWire p l child o.counter
 have site:o.quotient*z.divisor+v.carry=a:=(List.cons.inj (sibs.symm.trans (auth.trans path))).1
 have target:=ledger.target p l honestRank a (project 112 (h q)) v.carry v.rank o.quotient re.2.1 read site visible unique
 have equality:project 112 (h q)=project 112 (h orig):=by
   rw [target]
   have source:project 112 (h orig)=1+carry*z.words+honestRank:=re.1
   rw [source,rem]
 by_cases same:orig=q
 · left
   have limit:=counter_upper h start p l realChild honest issued.signed
   have cap: z.block*183<2^40:=(layerFacts ..).2.2.2.2.2.2.2
   obtain ⟨_,_,_,counter,e⟩:=digest_fields p p l l _ _ _ _ (limit.trans cap) room same
   have childEq:=e.symm
   exact ⟨childEq,by subst child;exact WotsInputs.signed_equal _ _ _ _ _ _ _ _ issued.signed hv auth counter.symm cuts⟩
 · right
   exact ⟨a,xs,path,honest.counter,WotsFresh.honest_counter h start p l realChild honest a xs path issued.signed,same,equality⟩

#print axioms digest_fields
#print axioms LayerEvidence.one_cell
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- At every signing site the child is fixed. Even at level zero it is the
unique forest root of the full position. -/
def honestChild (h:Hash) (start:StartFn) (forest:Position→Dig) (p:Position) (l:Fin 4):Dig:=
 match l.val with
 | 0=>forest p
 | 1=>rootAt h start p 0
 | 2=>rootAt h start p 1
 | _=>rootAt h start p 2

def SameSite (p q:Position) (l:Fin 4):Prop:=treeId p l=treeId q l ∧ leafId p l=leafId q l

theorem SameSite.index {p q:Position} {l:Fin 4} (eq:SameSite p q l):
    p.1.val=q.1.val ∧ p.2.val/Address.stride l=q.2.val/Address.stride l:=
 Prod.ext_iff.mp ((Address.physical_site p q l).mp (Prod.ext eq.1 eq.2))

theorem SameSite.route {p q:Position} {l:Fin 4} (eq:SameSite p q l):Logical.route p=Logical.route q:=by
 unfold Logical.route;rw [eq.index.1]

theorem SameSite.child {p q:Position} {l:Fin 4} (eq:SameSite p q l) (h:Hash) (start:StartFn) (forest:Position→Dig):
    honestChild h start forest p l=honestChild h start forest q l:=by
 obtain ⟨ordinal,suffix⟩:=eq.index
 have rt:=eq.route
 have lp:=p.2.isLt;have lq:=q.2.isLt
 fin_cases l
 · have full:p=q:=Prod.ext (Fin.ext ordinal) (Fin.ext (by simpa [Address.stride] using suffix))
   rw [full]
 all_goals
   unfold honestChild
   simp only
   unfold rootAt
   rw [rt]
   apply congrArg (treeRootWith h start (Logical.route q) _)
   by_cases deep:p.1.val<124
   · have other:q.1.val<124:=ordinal ▸ deep
     simp [treeId,Address.physical,Address.flag,Address.loc,Address.deep,Address.stride,Address.afterSize,Address.heightSize,deep,other,ordinal] at suffix ⊢
     omega
   · have other:¬q.1.val<124:=ordinal ▸ deep
     simp [treeId,Address.physical,Address.flag,Address.loc,Address.deep,Address.stride,Address.afterSize,Address.heightSize,deep,other,ordinal] at suffix ⊢
     omega

theorem SameSite.auth {p q:Position} {l:Fin 4} (eq:SameSite p q l) (h:Hash) (start:StartFn):authWith h start p l=authWith h start q l:=by
 simp only [authWith,pathIndex,firstLevel,eq.1,eq.2,eq.route,eq.index.1]

theorem SameSite.answer {p q:Position} {l:Fin 4} (eq:SameSite p q l) (h:Hash) (v:Dig) (c:Nat):answerAt h p l v c=answerAt h q l v c:=by
 have req:digestQuery l.val (leafId p l) (treeId p l) c v=digestQuery l.val (leafId q l) (treeId q l) c v:=by rw [eq.1,eq.2]
 unfold answerAt;rw [req,eq.route]

theorem SameSite.sign {p q:Position} {l:Fin 4} (eq:SameSite p q l) (h:Hash) (start:StartFn) (v:Dig):
    signOpening h start p l v=signOpening h start q l v:=by
 have each (a:Nat) (xs:List Nat) (c:Nat):atCounter h start p l v a xs c=atCounter h start q l v a xs c:=by
   simp only [atCounter,eq.answer _ _ _,eq.route,eq.1,eq.2]
 unfold signOpening
 rw [eq.auth]
 cases authWith h start q l with
 | nil=>rfl
 | cons a xs=>
   have equal:atCounter h start p l v a xs=atCounter h start q l v a xs:=funext (each a xs)
   simp only [equal,eq.route]

theorem IssuedCell.transport {h:Hash} {start:StartFn} {p q:Position} {l:Fin 4} {child:Dig} {o:Opening} {rank:Nat}
    (issued:IssuedCell h start p l child o rank) (same:SameSite p q l):IssuedCell h start q l child o rank:=by
 obtain ⟨v,read⟩:=issued.answer
 exact ⟨(same.sign _ _ _).symm.trans issued.signed,⟨v,(same.answer _ _ _).symm.trans read⟩⟩

/-- These facts describe the recorded signing cells, including partial signing attempts. -/
def IssuedHistory (h:Hash) (start:StartFn) (forest:Position→Dig) (log:List Served):Prop:=
 ∀a∈log,∃o,IssuedCell h start a.pos a.layer (honestChild h start forest a.pos a.layer) o a.rank

theorem IssuedHistory.at_site {h:Hash} {start:StartFn} {forest:Position→Dig} {log:List Served}
    (hist:IssuedHistory h start forest log) {p:Position} {l:Fin 4} {a:Served}
    (mem:a∈log) (site:a.sameSite p l):
    ∃o,IssuedCell h start p l (honestChild h start forest p l) o a.rank:=by
 obtain ⟨pa,la,rk⟩:=a
 obtain ⟨el,ht,lf⟩:=site
 change la=l at el;subst la
 have eq:SameSite pa p l:=⟨ht,lf⟩
 obtain ⟨op,cell⟩:=hist _ mem
 have tr:=cell.transport eq
 change IssuedCell h start p l (honestChild h start forest pa l) op rk at tr
 rw [eq.child] at tr
 exact ⟨op,tr⟩

theorem IssuedHistory.unique {h:Hash} {start:StartFn} {forest:Position→Dig} {log:List Served}
    (hist:IssuedHistory h start forest log) {p:Position} {l:Fin 4} {o:Opening} {rank:Nat}
    (this:IssuedCell h start p l (honestChild h start forest p l) o rank):
    ∀a∈log,a.sameSite p l→a.rank=rank:=by
 intro a mem same
 obtain ⟨o',other⟩:=hist.at_site mem same
 have eq:=Option.some.inj (other.signed.symm.trans this.signed)
 subst o'
 obtain ⟨_,x⟩:=other.answer
 obtain ⟨_,y⟩:=this.answer
 exact (Prod.mk.inj (Option.some.inj (x.symm.trans y))).2

#print axioms SameSite.child
#print axioms IssuedHistory.at_site
#print axioms IssuedHistory.unique
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833 Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- A paid difference is tied to one attained concrete verifier SHA input. -/
def AtRisk (h:Hash) (start:StartFn) (forest:Position→Dig) (p:Position) (l:Fin 4) (q:Query):Prop:=
 ∃target xs,authWith h start p l=target::xs ∧
   WotsFresh.threat h (layerWire p l (honestChild h start forest p l)) (params (route p) l.val) target q

theorem LayerEvidence.resolve {h:Hash} {start:StartFn} {forest:Position→Dig} {t:Table Vertex} {seen:Record Vertex}
    {log:List Served} (ledger:DisclosureState t log seen) (hist:IssuedHistory h start forest log)
    {p:Position} {l:Fin 4} {child root:Dig} {o:Opening} (ev:LayerEvidence h start seen p l child root o) (room:o.counter<2^40):
    (child=honestChild h start forest p l ∧ signOpening h start p l (honestChild h start forest p l)=some o) ∨
      AtRisk h start forest p l (layerWire p l child o.counter):=by
 by_cases prior:∃a∈log,a.sameSite p l
 · obtain ⟨a,ma,sa⟩:=prior
   obtain ⟨honest,issued⟩:=hist.at_site ma sa
   rcases ev.one_cell ledger room issued (hist.unique issued) with ⟨childOk,openingEq⟩|threat
   · exact Or.inl ⟨childOk,openingEq ▸ issued.signed⟩
   · exact Or.inr threat
 · obtain ⟨v,_,_,rank,_,_,_,cuts,_⟩:=ev
   exact False.elim ((ledger.unsigned p l v.rank rank (fun a ma same=>prior ⟨a,ma,same⟩)) cuts)

/-- The only alternative to the exact honest forest root and four openings
is a concrete digest query on the accepted verifier trace whose paid event occurs. -/
theorem Verification.descent {h:Hash} {start:StartFn} {forest:Position→Dig} {t:Table Vertex} {seen:Record Vertex}
    {log:List Served} (ledger:DisclosureState t log seen) (hist:IssuedHistory h start forest log)
    {msg:Message} {raw:Wire.Raw} {f:Forest.Verified} {ins outs:Fin 4→Dig}
    (obs:Verification h start seen msg raw f ins outs)
    (pk:PublicKey):
    let p:=f.decoded.position
    let ht:=htNodes f.decoded.route f.material
    (f.claim=forest p ∧ ∀l:Fin 4,signOpening h start p l (honestChild h start forest p l)=some (ht.atLayer l.val)) ∨
      ∃ (l:Fin 4) (q:Query),q∈SecretRead.reads h (OracleProgram.program pk msg raw) ∧
        q=layerWire p l (ins l) (ht.atLayer l.val).counter ∧ AtRisk h start forest p l q:=by
 intro p ht
 let outcome:=fun (l:Fin 4)=>ins l=honestChild h start forest p l ∧ signOpening h start p l (honestChild h start forest p l)=some (ht.atLayer l.val)
 let risk:=∃ (l:Fin 4) (q:Query),q∈SecretRead.reads h (OracleProgram.program pk msg raw) ∧
        q=layerWire p l (ins l) (ht.atLayer l.val).counter ∧ AtRisk h start forest p l q
 have resolve (l:Fin 4) (known:LayerEvidence h start seen p l (ins l) (outs l) (ht.atLayer l.val)):outcome l ∨ risk:=by
   rcases known.resolve ledger hist (decoded_counter f.decoded.route f.material l (Wire.valid_decode obs.material)) with ok|bad
   · exact Or.inl ok
   · exact Or.inr ⟨l,_,obs.trace pk l _ known.query_mem,rfl,bad⟩
 rcases resolve 3 obs.top with good3|bad
 · have root2:outs 2=rootAt h start p 2:=obs.joins.2.2.trans good3.1
   rcases resolve 2 (obs.layer 2 (congrArg (project 112) root2)) with good2|bad
   · have root1:outs 1=rootAt h start p 1:=obs.joins.2.1.trans good2.1
     rcases resolve 1 (obs.layer 1 (congrArg (project 112) root1)) with good1|bad
     · have root0:outs 0=rootAt h start p 0:=obs.joins.1.trans good1.1
       rcases resolve 0 (obs.layer 0 (congrArg (project 112) root0)) with good0|bad
       · left
         refine ⟨obs.input.symm.trans good0.1,?_⟩
         intro l;fin_cases l
         · exact good0.2
         · exact good1.2
         · exact good2.2
         · exact good3.2
       · exact Or.inr bad
     · exact Or.inr bad
   · exact Or.inr bad
 · exact Or.inr bad

#print axioms LayerEvidence.resolve
#print axioms Verification.descent
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- The extra draw attached to a canonical replay is unused.  This uniform
representation also covers hidden comparisons and adversarially malformed SHA. -/
def Action.result {D:Type} [DecidableEq D] (a:Action D) (q:Query) (t:Table D) (st:Record D) (bad:Bool) (form:Form) (y:Sample):
   (BitVec 256×Record D)×(Record D×Bool):=
 ((a.out t (fun _=>y.1) q,a.record t st),a.record t st,(bad || a.silentBit t st) || a.outputBit t form y)

theorem random_commit {D:Type} [DecidableEq D] (a:Action D) (q:Query) (t:Table D) (st:Record D) (bad:Bool) (form:Form):
  𝒮[((simulateQ (monitor t) (a.commit q form st)).run (st,bad))]=𝒮[(a.result q t st bad form) <$> ($ᵗ Sample)] :=by
 cases a with
 | take d=>
   simp only [Action.commit,reveal,StateT.run,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure,monitor,records,pure_bind,Action.result,Action.out,Action.record,Action.silentBit,Action.outputBit,Bool.or_false,map_eq_pure_bind]
   exact (CoinTable.ignore ($ᵗ Sample) _).symm
 | free=>
   let f:=fun y:BitVec 256=>((y,st),st,bad)
   have law:𝒮[f <$> ($ᵗ BitVec 256)]=𝒮[(fun y:Sample=>f y.1) <$> ($ᵗ Sample)] :=by
     calc _ = 𝒮[f <$> (Prod.fst <$> ($ᵗ Sample))] :=by rw [evalSPMF_map,evalSPMF_map,evalSPMF_map_fst_uniformSample_prod]
          _ = _ :=by simp only [Functor.map_map,Function.comp_def]
   simp only [Action.commit,execute,plain,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure]
   simp only [monitor,records,observe,StateT.run,bind_map_left,pure_bind,Action.result,Action.out,Action.record,Action.silentBit,Action.outputBit,Bool.or_false]
   rw [show (Action.free:Action D).result q t st bad form = (fun y:Sample=>f y.1) by
     funext y;simp [Action.result,Action.out,Action.record,Action.silentBit,Action.outputBit,f]]
   rw [←law,map_eq_pure_bind]
   congr 2
 | mismatch d=>
   simp only [Action.commit,execute,test,map_eq_bind_pure_comp,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure]
   simp only [monitor,StateT.run,bind_map_left,pure_bind,bind_assoc,Action.result,Action.out,Action.record,Action.outputBit,Action.silentBit,Bool.or_false,resolveTarget,Function.comp_def,map_eq_pure_bind]
   simp only [simulateQ_pure];rfl
 | check d x=>
   simp only [Action.commit,execute,probe,test,map_eq_bind_pure_comp,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run_bind,StateT.run_pure]
   simp only [monitor,records,StateT.run,bind_map_left,pure_bind,bind_assoc,Action.result,Action.out,Action.record,Action.outputBit,Action.silentBit,resolveTarget,Function.comp_def,map_eq_pure_bind]
   simp only [simulateQ_pure];rfl

#print axioms random_commit
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
open F5Caps2833.OracleSites F5Caps2833.PublicOracle Signer RawCalls
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
noncomputable section

structure Runs : Prop where
 key : ∀h sk,(evalWithAnswerFn h (submission.run .keygen sk)).output=some (Logical.keygen h sk)
 sign : ∀h sk m,(evalWithAnswerFn h (submission.run .sign (sk,m))).output=Logical.sign h sk m
 verify : ∀h m p s,(evalWithAnswerFn h (submission.run .verify (m,p,s))).output=
     (if Logical.verify h p m s then some () else none)
 keyCalls : ∀h sk,calls h (treeProgram sk false 3 0 none)≤calls h (submission.run .keygen sk)
 signCalls : ∀h sk m,calls h (signProgram sk m)≤calls h (submission.run .sign (sk,m))
 verifyCalls : ∀h m p s,calls h (verifier m p s)≤calls h (submission.run .verify (m,p,s))

theorem entries_real (cert:Runs) (h:Hash) : EntryRefines h submission (GameLog.entries h (policy h verifier)) := by
   intro prog input
   cases prog with
   | keygen=>exact ⟨cert.key h input,(key_calls h input).trans (cert.keyCalls h input)⟩
   | sign=>rcases input with ⟨sk,m⟩;exact ⟨cert.sign h sk m,(sign_calls h sk m).trans (cert.signCalls h sk m)⟩
   | verify=>rcases input with ⟨m,pk,b⟩;exact ⟨cert.verify h m pk b,cert.verifyCalls h m pk b⟩

theorem counted_independent (cert:Runs) (a:Adversary sizes) (Q:Nat) :
     Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
       expectedValue (CoinFamily.draw (response verifier a)) (fun g=>CoinFamily.liftRate
        (CoinFamily.ideal (JointCells.gameDomain a).val g (win Q)+F5Caps2833.PublicOracle.invoice)) :=
  measured_hybrid (entries_real cert) a Q

#print axioms counted_independent
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
end
