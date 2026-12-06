import ShrincsGolfCandidate.Caps2833.Security.AdvanceWinner
import ShrincsGolfCandidate.Caps2833.Security.AdaptiveBalance
import ShrincsGolfCandidate.Caps2833.Security.PlantScheme

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SaltAccount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
open Advance (Answer Answers hmsgAccept Entry Addresses escrow deposit)
open CacheWalk
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def form (q:Query):Bool:=(PublicPlant.address q).1.toNat%256==3
def owed (m:Message) (L:List Entry):List Entry :=L.filter (fun e=>decide (Addresses m e.1))
def kept (m:Message) (L:List Entry):List Entry :=L.filter (fun e=>!decide (Addresses m e.1))
theorem split_bill (m:Message) (L:List Entry):escrow (owed m L)+escrow (kept m L)=escrow L:= by
   induction L with
   | nil=>simp [owed,kept,Advance.escrow]
   | cons e L ih=>
     by_cases yes:Addresses m e.1 <;>simp [owed,kept,Advance.escrow,yes] at * <;>simpa only [add_assoc,add_comm,add_left_comm] using congrArg (fun z=>deposit e.2+z) ih

theorem message_unique {m n:Message} {q:Query} (a:Addresses m q) (b:Addresses n q):m=n:=by
  obtain ⟨salt,rfl⟩:=a;obtain ⟨counter,e⟩:=b
  obtain ⟨_,_,_,_,e0,e1,e2,e3⟩:=ForestFrame.words e
  have limbEq (j:Nat) (k:word64 n j%2^64=word64 m j%2^64):word64 n j=word64 m j:=by
    simpa only [Nat.mod_eq_of_lt (by exact BitVec.isLt _ : word64 n j<2^64),Nat.mod_eq_of_lt (by exact BitVec.isLt _ : word64 m j<2^64)] using k
  have k0:=limbEq 0 e0;have k1:=limbEq 1 e1;have k2:=limbEq 2 e2;have k3:=limbEq 3 e3
  apply BitVec.eq_of_toNat_eq
  simp only [word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at k0 k1 k2 k3
  have bm:=m.isLt;have bn:=n.isLt;omega

structure State where
 cache:ResidualCache
 seeds:Message→Option Answer
 ledger:List Entry

def Covers (s:State):Prop:=∀m,s.seeds m=none→∀q a,Addresses m q→s.cache q=some a→(q,hmsgAccept a)∈s.ledger

def start:State:=⟨∅,fun _=>none,[]⟩
theorem initial:Covers start:=by intro m _ q v _ eq; simp [start] at eq

def raw (s:State) (q:Query) (v:Answer):State:=
 ⟨s.cache.cacheQuery q v,s.seeds,if form q then (q,hmsgAccept v)::s.ledger else s.ledger⟩

theorem covers_raw (s:State) (cov:Covers s) (q:Query) (v:Answer):Covers (raw s q v):=by
   intro m unsigned r a addr present
   by_cases same:r=q
   · subst r
     have av:=Option.some.inj ((QueryCache.cacheQuery_self s.cache q v).symm.trans present)
     obtain ⟨salt,rfl⟩:=addr
     simp only [raw,form,PublicPlant.hmsg_tag,beq_self_eq_true,if_true,av,List.mem_cons_self]
   · have old:s.cache r=some a:=(QueryCache.cacheQuery_of_ne s.cache v same).symm.trans present
     have mem:=cov m unsigned r a addr old
     simp only [raw];split
     · exact List.mem_cons_of_mem _ mem
     · exact mem

def signed (s:State) (m:Message) (x:Answer) (a:Answers) (v:Good):State:=
 let r:=installed (rowMemo m x s.cache) a v
 ⟨(installRow m x s.cache r).2,Function.update s.seeds m (some x),kept m s.ledger⟩

open private replayPrefix_cache ActiveIndex from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
theorem other (s:State) (m:Message) (x:Answer) (a:Answers) (v:Good) (n:Message) (diff:n≠m)
 (q:Query) (addr:Addresses n q):(signed s m x a v).cache q=s.cache q:=by
   let r:=installed (rowMemo m x s.cache) a v
   have eq:=replayPrefix_cache (wire m x) hmsgAccept (fun i=>r (Fin.ofNat _ i)) (2^25) 0 s.cache
     (fun i j _ upper less=>distinct _ _ _ _ (by omega) (by omega) (by omega))
   apply eq.2 q
   intro i _ coll;apply diff;apply message_unique addr;exact ⟨_,coll⟩

theorem covers_signed (s:State) (cov:Covers s) (m:Message) (x:Answer) (a:Answers) (v:Good):Covers (signed s m x a v):=by
 intro n unsigned q z addr inside
 have ne:n≠m:=by rintro rfl;simp [signed] at unsigned
 have prior:s.seeds n=none:=by simpa only [signed,Function.update_of_ne ne] using unsigned
 rw [other s m x a v n ne q addr] at inside
 have old:=cov n prior q z addr inside
 simp only [signed,kept,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
 exact ⟨old,fun second=>ne (message_unique addr second)⟩

#print axioms covers_raw
#print axioms covers_signed
#print axioms split_bill
end
end ShrincsGolfCandidate.Caps2833.Security.SaltAccount
