import ShrincsGolfCandidate.Caps2833.Security.WotsFresh
import ShrincsGolfCandidate.Caps2833.Security.SaltOpening
import ShrincsGolfCandidate.F5_2871.SecCoverage
import ShrincsGolfCandidate.Caps2833.Security.NarrowTerminal

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.WotsFresh
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical
open F5_2871.SecPlanting F5_2871.SecTransfer F5_2871.SecCoverage
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- All other SHA answers can be fixed in advance. Conditioning on the already
queried memory permits charging a new digest call even when the adversary opened
that WOTS site before the first honest signing used it. -/
theorem fresh (E:Finset Query) (c:QueryCache HashSpec) (wire:Nat→Query) (z:Layer) (target:Nat)
 (q:Query) (mem:q∈E) (new_:c q=none) :
 Pr[fun t:Words E=>threat (extend E c t) wire z target q | ($ᵗ Words E)]≤ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) := by
   let mark:Hash→ProbComp Bool:=fun h=>pure (decide (threat h wire z target q))
   have opened:=extend_sample_query E c q mem (fun _ h=>mark h)
   rw [randomOracle.run_eq,new_] at opened
   simp only [bind_assoc,pure_bind] at opened
   have swap:=evalSPMF_bind_bind_swap ($ᵗ Dig) ($ᵗ Words E) (fun u t=>mark (extend E (c.cacheQuery q u) t))
   have law:=congrArg (fun μ=>Pr[(· =true) | μ]) (opened.trans swap)
   rw [probEvent_evalSPMF,probEvent_evalSPMF] at law
   simp only [probEvent_bind_eq_expectedValue,mark,probEvent_pure,decide_eq_true_eq] at law
   rw [←mean_indicator,law]
   refine (expectedValue_mono _ (fun base=>?_)).trans_eq (mean_const _ _)
   rw [mean_indicator ($ᵗ Dig) (fun u=>threat (extend E (c.cacheQuery q u) base) wire z target q)]
   have update (u:Dig) : extend E (c.cacheQuery q u) base=Function.update (extend E c base) q u := by
     funext p
     by_cases eq:p=q
     · subst p;simp only [extend,QueryCache.cacheQuery_self,Option.getD_some,Function.update_self]
     · simp only [extend,QueryCache.cacheQuery_of_ne _ _ eq,Function.update_of_ne eq]
   simpa only [update] using one (extend E c base) wire z target q

#print axioms fresh
end
end ShrincsGolfCandidate.Caps2833.Security.WotsFresh
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify F5Caps2833
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure DigestSite where
 pos:Position
 layer:Fin 4
 counter:Fin (2^40)
 child:Dig

def DigestSite.query (d:DigestSite):Query:=layerWire d.pos d.layer d.child d.counter.val

def parseDigest (q:Query):Option DigestSite:=if h:∃d:DigestSite,d.query=q then some h.choose else none

theorem parsed_site (d:DigestSite):
    ∃a,parseDigest d.query=some a ∧ a.layer=d.layer ∧ SameSite a.pos d.pos d.layer ∧ a.counter=d.counter ∧ a.child=d.child:=by
 let witness:∃a:DigestSite,a.query=d.query:=⟨d,rfl⟩
 let a:=witness.choose
 have mem:a.query=d.query:=witness.choose_spec
 obtain ⟨hl,lf,tr,ct,ch⟩:=digest_fields a.pos d.pos a.layer d.layer a.counter.val d.counter.val a.child d.child a.counter.isLt d.counter.isLt mem
 exact ⟨a,dif_pos witness,hl,⟨hl ▸ tr,hl ▸ lf⟩,Fin.ext ct,ch⟩

def rowRoot (t:Table Vertex) (p:Position) (l:Fin 4):Dig:=
 publicAt t (rowSite l (treeId p l) (if l.val=3 then 9 else (params (route p) l.val).height) 0)

def fixedChild (t:Table Vertex) (forest:Position→Dig) (p:Position) (l:Fin 4):Dig:=
 match l.val with
 | 0=>forest p
 | 1=>rowRoot t p 0
 | 2=>rowRoot t p 1
 | _=>rowRoot t p 2

def firstSibling (t:Table Vertex) (p:Position) (l:Fin 4):Nat:=
 (siblings (fun d i=>publicAt t (rowSite l (treeId p l) d i)) (params (route p) l.val).height (firstLevel p l) (pathIndex p l)).headD 0

def digestRisk (t:Table Vertex) (forest:Position→Dig) (h:Hash) (q:Query):Prop:=
 match parseDigest q with
 | none=>False
 | some a=>WotsFresh.threat h (layerWire a.pos a.layer (fixedChild t forest a.pos a.layer)) (params (route a.pos) a.layer.val)
      (firstSibling t a.pos a.layer) q

theorem fixed_child (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) (forest:Position→Dig) (p:Position) (l:Fin 4):
 honestChild (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) forest p l=fixedChild t forest p l:=by
 fin_cases l
 · rfl
 all_goals exact scheme_root E all (familyAt t) (publicAt t) base p _

theorem risk_residual (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
    (forest:Position→Dig) (p:Position) (l:Fin 4) (child:Dig) (counter:Nat) (room:counter<2^40)
    (bad:AtRisk (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) forest p l (layerWire p l child counter)):
    digestRisk t forest (extend E ∅ base) (layerWire p l child counter):=by
 let scheme:=schemeHash E (familyAt t) (publicAt t) base
 let start:=labelStart (familyAt t)
 let q:=layerWire p l child counter
 let z:=params (route p) l.val
 let d:DigestSite:=⟨p,l,⟨counter,room⟩,child⟩
 obtain ⟨⟨pc,lc,cc,xc⟩,parse,same,loc,_,_⟩:=parsed_site d
 change lc=l at same;subst lc
 change SameSite pc p l at loc
 change parseDigest q=some ⟨pc,l,cc,xc⟩ at parse
 unfold digestRisk
 rw [show parseDigest (layerWire p l child counter)=some ⟨pc,l,cc,xc⟩ from parse]
 obtain ⟨a,xs,path,bad⟩:=bad
 have encoded:fixedChild t forest pc l=honestChild scheme start forest p l:=
     (fixed_child E all t base forest pc l).symm.trans (loc.child scheme start forest)
 have row:firstSibling t pc l=a:=by
   have canonical:authWith scheme start pc l=siblings (fun d i=>publicAt t (rowSite l (treeId pc l) d i)) (params (route pc) l.val).height (firstLevel pc l) (pathIndex pc l):=auth_read E all start _ _ base pc l
   unfold firstSibling;rw [←canonical,loc.auth scheme start,path];rfl
 let wire:=layerWire p l (honestChild scheme start forest p l)
 have prog:layerWire pc l (fixedChild t forest pc l)=wire:=by
   funext i;unfold layerWire;rw [loc.1,loc.2,encoded];rfl
 have fresh (x:Dig) (i:Nat):scheme (layerWire p l x i)=extend E ∅ base (layerWire p l x i):=by
   have inc:layerWire p l x i∈E:=all ((mem_structuredQueries _).2 (by decide : 0<7))
   have raw:=fresh_digest E (familyAt t) (publicAt t) base l.val (leafId p l) (treeId p l) i x inc
   have actual:digestQuery l.val (leafId p l) (treeId p l) i x∈E:=inc
   exact raw.trans (by simp [layerWire,extend,QueryCache.empty_apply,actual])
 dsimp only
 rw [prog,loc.route,row]
 obtain ⟨i,picked,different,equal⟩:=bad
 refine ⟨i,?_,different,?_⟩
 · unfold WotsFresh.scan at picked ⊢
   let pred:=WotsFresh.accept z a
   have funEq:(fun j=>pred (scheme (wire j)))=(fun j=>pred (extend E ∅ base (wire j))):=funext (fun j=>congrArg pred (fresh _ j))
   change F5_2871.Spec.findCtrAux (fun j=>pred (scheme (wire j))) (183*z.block) 0=some i at picked
   rw [funEq] at picked;exact picked
 · change project 112 (scheme q)=project 112 (scheme (wire i)) at equal
   rw [show scheme q=extend E ∅ base q from fresh _ _,show scheme (wire i)=extend E ∅ base (wire i) from fresh _ _] at equal
   exact equal

/-- The selected verifier target is fixed by the public table and request
header before the fresh SHA word is sampled, also for queries issued before
the corresponding signing request. There is one merkle fee for this query. -/
theorem digest_price (E:Finset Query) (c:QueryCache HashSpec) (t:Table Vertex) (forest:Position→Dig) (q:Query)
    (inside:q∈E) (fresh:c q=none):
    Pr[fun b:Words E=>digestRisk t forest (extend E c b) q | ($ᵗ Words E)]≤ENNReal.ofReal (Fees.merkle:ℝ):=by
 cases site:parseDigest q with
 | none=>
   have impossible:Pr[fun b:Words E=>digestRisk t forest (extend E c b) q | ($ᵗ Words E)]=0:=by
     apply probEvent_eq_zero_iff.mpr;intro b _;simp [digestRisk,site]
   rw [impossible];exact zero_le
 | some d=>
   simp only [digestRisk,site]
   exact WotsFresh.fresh E c _ _ _ q inside fresh

#print axioms parsed_site
#print axioms risk_residual
#print axioms digest_price
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify F5Caps2833
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- This is exactly the `Issued.forestSite` address, independent of every
digest query and shared by every row-shaped disclosure at that position. -/
def forestRoot (t:Table Vertex) (p:Position):Dig:=publicAt t (ForestRecipe.headerSite (ForestRecipe.outerTag 0 0) (Address.flat p))

theorem digest_tag_of_risk (t:Table Vertex) (forest:Position→Dig) (h:Hash) (q:Query) (risk:digestRisk t forest h q):
    (address q).1.toNat%256=36:=by
 by_cases ok:∃d:DigestSite,d.query=q
 · obtain ⟨d,rfl⟩:=ok;exact digest_tag ..
 · simp [digestRisk,parseDigest,ok] at risk

private theorem coarse_total (p:Position) (m:Wire.Material) (ok:Wire.Valid (route p) m):
   let ht:=htNodes (route p) m
   coarse p 0 ht.o0+coarse p 1 ht.o1+coarse p 2 ht.o2+coarse p 3 ht.o3≤182:=by
 have sum:=ok.2.2.2
 cases rt:route p <;>simp [coarse,htNodes,layerNodes,reverseFour,params,Wire.coarse,Wire.bucket,Wire.Simplex.sum4,rt] at sum ⊢ <;>omega

theorem decoded_honest {h:Hash} {start:StartFn} {p:Position} {m:Wire.Material} {forest:Position→Dig}
    (valid:Wire.Valid (route p) m)
    (openings:∀l:Fin 4,signOpening h start p l (honestChild h start forest p l)=some ((htNodes (route p) m).atLayer l.val)):
    htSignWith h start p (forest p)=some (htNodes (route p) m):=by
 let ht:=htNodes (route p) m
 have a:signOpening h start p 0 (forest p)=some ht.o0:=openings 0
 have b:signOpening h start p 1 (rootAt h start p 0)=some ht.o1:=openings 1
 have c:signOpening h start p 2 (rootAt h start p 1)=some ht.o2:=openings 2
 have d:signOpening h start p 3 (rootAt h start p 2)=some ht.o3:=openings 3
 have total:coarse p 0 ht.o0+coarse p 1 ht.o1+coarse p 2 ht.o2+coarse p 3 ht.o3≤182:=coarse_total p m valid
 have none0:¬182<coarse p 0 ht.o0:=by omega
 have none1:¬182<coarse p 0 ht.o0+coarse p 1 ht.o1:=by omega
 have none2:¬182<coarse p 0 ht.o0+coarse p 1 ht.o1+coarse p 2 ht.o2:=by omega
 simp only [htSignWith,capOpening,a,b,c,d,Bind.bind,Option.bind,pure,Nat.zero_add,none0,none1,none2,Nat.not_lt.mpr total,if_false]
 rfl

/-- Endpoint of the HT part of the strong-forgery reduction: either the
complete honest local signer replays on the true forest root, or an attained
query of the actual verifier satisfies a single header-indexed random-oracle
event. Its pointwise price is `digest_price`. -/
theorem Verification.verdict (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) (seen:Record Vertex)
    (log:List Served) (ledger:DisclosureState t log seen)
    (hist:IssuedHistory (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) (forestRoot t) log)
    {msg:Message} {raw:Wire.Raw} {f:Forest.Verified} {ins outs:Fin 4→Dig}
    (obs:Verification (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) seen msg raw f ins outs)
    (pk:PublicKey):
    let h:=schemeHash E (familyAt t) (publicAt t) base
    (f.claim=forestRoot t f.decoded.position ∧ htSignWith h (labelStart (familyAt t)) f.decoded.position f.claim=some (htNodes f.decoded.route f.material)) ∨
    ∃q∈SecretRead.reads h (OracleProgram.program pk msg raw),digestRisk t (forestRoot t) (extend E ∅ base) q:=by
   intro h
   rcases obs.descent ledger hist pk with ⟨claim,openings⟩|⟨l,q,queried,eq,threat⟩
   · left
     have valid:=Wire.valid_decode obs.material
     rw [obs.routeMatch] at valid openings ⊢
     exact ⟨claim,claim ▸ decoded_honest valid openings⟩
   · right
     refine ⟨q,queried,?_⟩
     rw [eq] at threat ⊢
     exact risk_residual E all t base _ _ l (ins l) _ (decoded_counter f.decoded.route f.material l (Wire.valid_decode obs.material)) threat

#print axioms digest_tag_of_risk
#print axioms decoded_honest
#print axioms Verification.verdict
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end
