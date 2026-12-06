import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Verify.Chain
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Verify.BootStable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtOracle
open ShrincsGolf Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def chain (l lf tree c : Nat) : Nat → Nat → Nat → OracleComp HashSpec Nat
  | 0,_,v=>pure v
  | n+1,i,v=>do
      let raw ← HashSpec.query (chainQuery l lf tree c i v)
      chain l lf tree c n (i+1) (project 113 raw)

theorem chain_eval (h : Hash) (l lf tree c n i v : Nat) :
    evalWithAnswerFn h (chain l lf tree c n i v)=HonestLayer.chain (step h l tree lf c) i n v := by
  induction n generalizing i v with
  | zero=>rfl
  | succ n ih=>rw [chain,HonestLayer.chain,evalWithAnswerFn_bind];exact ih _ _

def vector {α β : Type} (f : α → OracleComp HashSpec β) : List α → OracleComp HashSpec (List β)
  | []=>pure []
  | a::xs=>do
    let x ← f a
    let rest ← vector f xs
    return x::rest

theorem vector_eval {α β : Type} (h : Hash) (f : α → OracleComp HashSpec β) (xs : List α) :
    evalWithAnswerFn h (vector f xs)=xs.map (fun x=>evalWithAnswerFn h (f x)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [vector,evalWithAnswerFn_bind,evalWithAnswerFn_pure,List.map_cons,ih]

def ends (r : Bool) (l tree lf rank : Nat) (opens : List Nat) : OracleComp HashSpec (List Nat) :=
  let z:=params r l
  vector (fun c : Fin z.len=>
    let d:=digits z rank c.val
    chain l lf tree c.val (z.cap c.val-d) d (opens[c.val]?.getD 0)) (List.ofFn (fun c=>c))

theorem ends_eval (h : Hash) (r : Bool) (l tree lf rank : Nat) (opens : List Nat) :
    evalWithAnswerFn h (ends r l tree lf rank opens)=continueEnds h r l tree lf rank opens := by
  simp only [ends,vector_eval,List.map_ofFn,chain_eval,continueEnds,Function.comp_def]

private theorem read_query (h : Hash) (q : Query) :
    evalWithAnswerFn h (liftM (OracleSpec.query (spec:=HashSpec) q))=h q := rfl

def climb (l tree : Nat) : List Nat→Nat→Nat→Dig→OracleComp HashSpec Dig
 | [],_,_,raw=>pure raw
 | sib::xs,d,i,raw=>do
   let j:=i/2
   let cur:=project 112 raw
   let q:=if i%2=0 then mergeQuery l (d+1) j tree cur sib else mergeQuery l (d+1) j tree sib cur
   let parent ← HashSpec.query q
   climb l tree xs (d+1) j parent

theorem climb_eval (h : Hash) (l tree : Nat) (xs : List Nat) (d i : Nat) (raw : Dig) :
    evalWithAnswerFn h (climb l tree xs d i raw)=climbWire (merge h l tree) xs d i raw := by
  induction xs generalizing d i raw with
  | nil=>rfl
  | cons s xs ih=>
    rw [climb,climbWire,evalWithAnswerFn_bind]
    simp only [read_query]
    rw [ih]
    by_cases b : i%2=0 
    · simp [b,merge]
      exact congrArg (fun q : Query=>climbWire (merge h l tree) xs (d+1) (i/2) (h q)) (if_pos b)
    · simp [b,merge]
      exact congrArg (fun q : Query=>climbWire (merge h l tree) xs (d+1) (i/2) (h q)) (if_neg b)

def opening (p : Position) (l : Fin 4) (child : Dig) (o : Opening) : OracleComp HashSpec (Option Dig) := do
  let r:=route p
  let lf:=leafId p l
  let tree:=treeId p l
  let z:=params r l.val
  let raw ← HashSpec.query (digestQuery l.val lf tree o.counter child)
  let some (carry,rank):=readRank z (project 112 raw) | return none
  let sib:=o.quotient*z.divisor+carry
  if sib≥MerkleSize then return none
  let nodes ← ends r l.val tree lf rank o.chains
  let leaf ← HashSpec.query (leafQuery l.val lf tree nodes)
  let root ← climb l.val tree (sib::o.outer) (firstLevel p l) (pathIndex p l) leaf
  return some root

theorem opening_eval (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (o : Opening) :
    evalWithAnswerFn h (opening p l child o)=verifyOpening h p l child o := by
  unfold opening verifyOpening answerAt
  simp only [evalWithAnswerFn_bind,read_query]
  cases hit : readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) o.counter child))) with
  | none=>rfl
  | some pair=>
    rcases pair with ⟨carry,rank⟩
    by_cases bad : o.quotient*(params (route p) l.val).divisor+carry≥MerkleSize
    · simp [hit,bad,evalWithAnswerFn_pure]
    · simp [hit,bad,evalWithAnswerFn_bind,evalWithAnswerFn_pure,read_query,ends_eval,climb_eval] <;> rw [ends_eval]

def bindSome {α β : Type} (m : OracleComp HashSpec (Option α)) (f : α→OracleComp HashSpec (Option β)) :=
 m >>= fun x=>match x with | none=>pure none | some a=>f a

theorem eval_bindSome {α β : Type} (h : Hash) (m : OracleComp HashSpec (Option α)) (f : α→OracleComp HashSpec (Option β)) :
 evalWithAnswerFn h (bindSome m f)=(evalWithAnswerFn h m).bind (fun x=>evalWithAnswerFn h (f x)) := by
 rw [bindSome,evalWithAnswerFn_bind]
 cases evalWithAnswerFn h m <;> rfl

def verify (p : Position) (child : Dig) (s : HT) : OracleComp HashSpec (Option Dig) :=
 bindSome (opening p 0 child s.o0) fun a=>
 bindSome (opening p 1 a s.o1) fun b=>
 bindSome (opening p 2 b s.o2) fun c=>opening p 3 c s.o3

theorem verify_eval (h : Hash) (p : Position) (child : Dig) (s : HT) :
    evalWithAnswerFn h (verify p child s)=htVerify h p child s := by
 simp only [verify,eval_bindSome,opening_eval,htVerify]
 rfl

#print axioms opening_eval
#print axioms verify_eval
end ShrincsGolfCandidate.Caps2833.Verify.HtOracle
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ChainModel OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def nodeValue (d : Node) := d.1.toNat+2^64*d.2.1.toNat+2^113*d.2.2.toNat

theorem nodeValue_node (v : Nat) (bound : v<Logical.ChainSize) : nodeValue (nodeOf v)=v := by
  simp only [nodeValue,nodeOf,BitVec.toNat_ofNat]
  unfold Logical.ChainSize at bound
  omega

theorem ideal (l lf tree c n i v : Nat) (bound : v<Logical.ChainSize) :
    nodeValue <$> loop (header l lf c i) (.ofNat 64 tree) (nodeOf v) n=HtOracle.chain l lf tree c n i v := by
  induction n generalizing i v with
  | zero=>rw [loop,HtOracle.chain];simp [nodeValue_node v bound]
  | succ n ih=>
    rw [loop,HtOracle.chain,map_bind,logical_query,header_next]
    apply congrArg (fun f : BitVec 256 → OracleComp HashSpec Nat=>qQuery (Logical.chainQuery l lf tree c i v) >>= f)
    funext a
    rw [triple_node]
    exact ih _ _ (Logical.project_lt 113 a)

theorem run_exact (n l lf tree c i v : Nat) (s : MachineState) (pr : Invariant s (header l lf c i)
      (.ofNat 64 tree) (nodeOf v) n) (count : n<2^64) (bound : v<Logical.ChainSize) :
    SimRun verifyImage s (HtOracle.chain l lf tree c n i v) (26*n) (fun t ans cost=>
      ∃ d,Post s t (.ofNat 64 tree) n d cost ∧ ans=nodeValue d) := by
  rw [←ideal l lf tree c n i v bound]
  exact (loop_run n s _ _ _ pr count).map nodeValue

#print axioms run_exact
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ChainModel OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem canonical_run (n l lf tree c i v : Nat) (s : MachineState) (pr : Invariant s (header l lf c i)
      (.ofNat 64 tree) (nodeOf v) n) (count : n<2^64) (bound : v<Logical.ChainSize) :
    SimRun verifyImage s (HtOracle.chain l lf tree c n i v) (26*n) (fun t ans cost=>
      Post s t (.ofNat 64 tree) n (nodeOf ans) cost ∧ ans<Logical.ChainSize) := by
  induction n generalizing s i v with
  | zero =>
    rw [HtOracle.chain]
    apply (SimRun.of_steps_val v (Steps.refl (image:=verifyImage) s)).conseq (by decide)
    rintro t ans k ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩,bound⟩
  | succ n ih =>
    have pc:s.pc=0x1c94#64:=by simpa using pr.pc
    have hash:=round_run s pc pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr,logical_query] at hash
    rw [HtOracle.chain]
    have full:=hash.bind (m₂:=26*n)
      (ideal₂:=fun ans=>HtOracle.chain l lf tree c n (i+1) (Logical.project 113 ans))
      (P₂:=fun t _ _ u ans k=>Post t u (.ofNat 64 tree) n (nodeOf ans) k ∧ ans<Logical.ChainSize)
      (fun t ans k h _=>by
        obtain ⟨rfl,rfl⟩:=h
        have next:=advance_invariant s ans pr count
        rw [header_next,triple_node] at next
        exact ih (i+1) _ (advance s ans) next (by omega) (Logical.project_lt 113 ans))
    apply full.conseq (by omega)
    rintro t ans k ⟨u,a,k1,k2,⟨rfl,rfl⟩,_,⟨⟨pc',result,frame,regs,mem,rfl⟩,inside⟩,_,rfl⟩ _
    refine ⟨⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩,inside⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms canonical_run
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ChainModel OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def digitCost (cap digit : Nat) : ExecCost :=
  if cap=digit then ⟨1,1,0,0⟩ else ⟨6+26*(cap-digit),9+167*(cap-digit),cap-digit,cap-digit⟩

theorem dispatch_chain (s : MachineState) (pc:s.pc=0x1c70#64)
    (l lf tree c d cap v : Nat) (args:DispatchArgs s (header l lf c d) (.ofNat 64 tree) (nodeOf v) d cap)
    (range:d≤cap) (small:cap<2^64) (bound:v<Logical.ChainSize) :
    SimRun verifyImage s (HtOracle.chain l lf tree c (cap-d) d v) (6+26*(cap-d)) (fun t ans cost=>
      t.pc=0x1b94#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=nodeOf ans ∧
      ans<Logical.ChainSize ∧ Frame t (.ofNat 64 tree) ∧ RegsPreserved clobbered s t ∧
      (∀ a,Outside a → t.getMem a=s.getMem a) ∧ cost=digitCost cap d) := by
  have branch:=dispatch s pc args range small
  by_cases e:cap=d
  · rw [if_pos e] at branch
    obtain ⟨step,dest⟩:=branch
    rw [e,Nat.sub_self,HtOracle.chain]
    apply (SimRun.of_steps_val v step).conseq (by decide)
    rintro t ans cost ⟨rfl,rfl,rfl⟩ _
    exact ⟨dest,args.nodeAt,bound,⟨args.stack,args.divisor,args.res,args.stride,args.nocapture,args.treeAt,args.zero4,args.zero5,args.zero7⟩,fun k _=>by cases k <;>rfl,fun _ _=>rfl,by simp [digitCost]⟩
  · rw [if_neg e] at branch
    obtain ⟨step,pr⟩:=branch
    have body:=canonical_run (cap-d) l lf tree c d v _ pr (by omega) bound
    apply (SimRun.steps_then step body).conseq (by omega)
    rintro t ans cost ⟨sub,⟨⟨dest,node,frame,regs,mem,rfl⟩,inside⟩,_,rfl⟩ _
    refine ⟨dest,node,inside,frame,?_,fun a ha=>mem a ha,?_⟩
    · intro r hr
      rw [regs r hr]
      cases r <;>first | rfl | simp [clobbered] at hr
    · simp [digitCost,e,ExecCost.add]

#print axioms dispatch_chain
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Verify.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffc10#64
abbrev src : Word := 0xdffc30#64
abbrev result : Word := 0xdffee8#64
def finish (t : MachineState) := b1d84 (b1d54 (b1d44 (b1d14 t)))

theorem return_steps (t : MachineState) (pc : t.pc=0x1d14#64) (ss : t.getReg .x2=sp)
    (out : t.getReg .x6=result) : Steps verifyImage t 30 42 (finish t) := by
  let u:=b1d14 t
  let v:=b1d44 u
  let w:=b1d54 v
  have usu:u.getReg .x2=sp:=ss
  have us6:u.getReg .x6=result:=out
  have vsp:v.getReg .x2=sp:=ss
  have h1:=b1d14_steps t pc (by simp [Result.obligs,b1d14Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,out,sp,result] <;> decide)
  have h2:=b1d44_steps u rfl (by simp [Result.obligs,b1d44Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,usu,us6,sp,result] <;> decide)
  have h3:=b1d54_steps v rfl (by simp [Result.obligs,b1d54Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vsp,sp] <;> decide)
  have h4:=b1d84_steps w rfl (by trivial)
  exact ((h1.trans h2).trans h3).trans h4

theorem return_abi (t : MachineState) (ss : t.getReg .x2=sp) :
    (finish t).getReg .x2=0xdffe70#64 ∧ (finish t).pc=(t.getReg .x1 &&& 0xfffffffffffffffe#64) := by
  have base (v : MachineState) : (b1d84 v).getReg .x2=v.getReg .x2+608#64 ∧
       (b1d84 v).pc=(v.getReg .x1 &&& 0xfffffffffffffffe#64):=⟨rfl,rfl⟩
  have rv (u : MachineState) : (b1d54 (b1d44 (b1d14 u))).getReg .x2=u.getReg .x2 ∧
      (b1d54 (b1d44 (b1d14 u))).getReg .x1=u.getReg .x1:=⟨rfl,rfl⟩
  obtain ⟨stack,ret⟩:=base (b1d54 (b1d44 (b1d14 t)))
  rw [(rv t).1,ss] at stack
  rw [(rv t).2] at ret
  exact ⟨stack,ret⟩

private theorem output_words (t : MachineState) (ss : t.getReg .x2=sp) (out : t.getReg .x6=result)
    (res : t.getReg .x7=22193#64) :
    ((finish t).getMem result,(finish t).getMem (result+8),(finish t).getMem (result+16))=
    (t.getMem sp,(t.getMem (sp+8) <<< 16) >>> 16,
       rv64_remu (rv64_remu (t.getMem (sp+24)) 36079#64 * 22193#64 + rv64_remu (t.getMem (sp+16)) 36079#64) 36079#64) := by
  simp [finish,b1d84,b1d54,b1d44,b1d14,b1d84Sym.res,b1d54Sym.res,b1d44Sym.res,b1d14Sym.res,
    Result.toState_getMem,Result.toState_getReg,E.eval,memEval,Addr.eval,BinOp.eval,RegFile.get,ss,out,res,sp,result,rv64_remu]
  <;> rfl

theorem run (s : MachineState) (pc : s.pc=0x1d00#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x6=result) (res : s.getReg .x7=22193#64) (f : Fin 48 → Nat)
    (frame : HashFrame.wordsAt s src 48 f) :
    SimRun verifyImage s (qQuery (⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn f))⟩:Query)) 35
      (fun t ans c=> (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 ans ∧
        t.getReg .x2=0xdffe70#64 ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ c=⟨35,826,6,1⟩) := by
  let p:=b1d00 s
  have ps:p.getReg .x10=src:=by change s.getReg .x2+32=src;rw [ss];rfl
  have pd:p.getReg .x12=sp:=ss
  have words : HashFrame.wordsAt p src 48 f:=frame
  have input:=HashFrame.query6 p src f ps rfl (by decide) (by decide) words
  have valid:=hashArgumentsValid_of p src sp 6 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=SimRun.steps_then (b1d00_steps s pc (by trivial))
    (SimRun.of_hash (b1d10_fetch p rfl) rfl valid input)
  apply h.then_steps_var (M:=30)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let u:=writeHash p ans
  have us:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans ss
  have u6:u.getReg .x6=result:=(writeHash_getReg _ _ _).trans out
  have u7:u.getReg .x7=22193#64:=(writeHash_getReg _ _ _).trans res
  obtain ⟨reg,ret⟩:=return_abi u us
  have ra:u.getReg .x1=s.getReg .x1:=writeHash_getReg _ _ _
  rw [ra] at ret
  refine ⟨30,42,finish u,by decide,return_steps u rfl us u6,?_,reg,ret,rfl⟩
  obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words p ans
  rw [pd] at v0 v1 v2 v3
  rw [output_words u us u6 u7,show u.getMem sp=_ from v0,show u.getMem (sp+8)=_ from v1,
      show u.getMem (sp+16)=_ from v2,show u.getMem (sp+24)=_ from v3,BitVec.add_comm]
  rfl

#print axioms return_steps
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.LeafHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def body (ends : List Nat) := ends.flatMap (fun x=>[x,x/2^64])
def high (ends : List Nat) :=
  (List.range ends.length).foldl (fun acc i=>acc+(ends[i]!/2^128)*2^i) 0
def words (l lf tree : Nat) (ends : List Nat) :=
  (28+256*l+4096*lf+2^24*tree)::(body ends++List.replicate (46-(body ends).length) 0++[high ends])

theorem body_size (ends : List Nat) : (body ends).length=2*ends.length := by
  induction ends with
  | nil=>rfl
  | cons a xs ih=>simp only [body,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *;omega

theorem words_size (l lf tree : Nat) (ends : List Nat) (bound : ends.length≤23) :
    (words l lf tree ends).length=48 := by simp [words,body_size];omega

theorem pack (l lf tree : Nat) (ends : List Nat) (bound : ends.length≤23) :
    Logical.leafQuery l lf tree ends=
      (⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn (fun i : Fin 48=>(words l lf tree ends)[i.val]?.getD 0)))⟩:Query) := by
  change (⟨5,BitVec.ofNat 3072 (Logical.packWords (words l lf tree ends))⟩:Query)=_
  congr 3
  apply List.ext_getElem
  · rw [words_size _ _ _ _ bound,List.length_ofFn]
  · intro j hj hk
    rw [List.getElem_ofFn]
    simp only [List.getElem?_eq_getElem hj,Option.getD_some]

theorem logical_run (s : MachineState) (pc : s.pc=0x1d00#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x6=result) (res : s.getReg .x7=22193#64) (l lf tree : Nat) (ends : List Nat)
    (bound : ends.length≤23)
    (frame : HashFrame.wordsAt s src 48 (fun i=>(words l lf tree ends)[i.val]?.getD 0)) :
    SimRun verifyImage s (qQuery (Logical.leafQuery l lf tree ends)) 35
      (fun t ans c=> (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 ans ∧
        t.getReg .x2=0xdffe70#64 ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ c=⟨35,826,6,1⟩) := by
  rw [pack _ _ _ _ bound]
  exact run s pc ss out res _ frame

#print axioms logical_run
end ShrincsGolfCandidate.Caps2833.Verify.LeafHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def slot (r : Reg) : Option Nat := match r with
 | .x8=>some 600 | .x9=>some 592 | .x18=>some 584 | .x19=>some 576
 | .x20=>some 568 | .x21=>some 560 | .x22=>some 552 | .x23=>some 544
 | .x24=>some 536 | .x25=>some 528 | .x26=>some 520 | .x27=>some 512 | _=>none
def Saved (entry s : MachineState) := ∀r o,slot r=some o → s.getMem (sp+BitVec.ofNat 64 o)=entry.getReg r

def Outside (a : Word) : Prop := a.toNat<sp.toNat ∨
    (sp.toNat+608≤a.toNat ∧ (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat))

private theorem frame (u : MachineState) (ss:u.getReg .x2=sp) (out:u.getReg .x6=result)
    (a : Word) (n0:a≠result) (n1:a≠result+8) (n2:a≠result+16) :
    (b1d44 (b1d14 u)).getMem a=u.getMem a := by
  simp [b1d44,b1d14,b1d44Sym.res,b1d14Sym.res,Result.toState_getMem,Result.toState_getReg,
    memEval,Addr.eval,E.eval,RegFile.get,ss,out,result] at n0 n1 n2 ⊢
  simp [n0,n1,n2]

theorem restores (entry u : MachineState) (ss:u.getReg .x2=sp) (out:u.getReg .x6=result)
    (keep:Saved entry u) (r : Reg) (o : Nat) (save:slot r=some o) : (finish u).getReg r=entry.getReg r := by
  let v:=b1d44 (b1d14 u)
  have vs:v.getReg .x2=sp:=ss
  rw [←keep r o save]
  have size:512≤o ∧ o≤600:=by cases r <;>simp [slot] at save <;>omega
  have neq (k:Nat) (inside:k≤16) : sp+BitVec.ofNat 64 o≠result+BitVec.ofNat 64 k:=by
    intro e
    have q:=congrArg BitVec.toNat e
    simp only [BitVec.toNat_add,sp,result,BitVec.toNat_ofNat] at q
    omega
  have same:=frame u ss out (sp+BitVec.ofNat 64 o) (by exact neq 0 (by decide)) (neq 8 (by decide)) (neq 16 (by decide))
  rw [←same]
  change (b1d84 (b1d54 v)).getReg r=v.getMem _
  cases r <;>simp [slot] at save <;>subst o <;>
    simp [b1d84,b1d54,b1d84Sym.res,b1d54Sym.res,Result.toState_getReg,
      RegFile.get,E.eval,Addr.eval,vs] <;>rfl

abbrev completed (s : MachineState) (ans : BitVec 256) := finish (writeHash (b1d00 s) ans)

theorem final_state (s : MachineState) (pc:s.pc=0x1d00#64) (ss:s.getReg .x2=sp)
    (out:s.getReg .x6=result) (l lf tree : Nat) (ends : List Nat) (bound:ends.length≤23)
    (mem:HashFrame.wordsAt s src 48 (fun i=>(words l lf tree ends)[i.val]?.getD 0)) :
    SimRun verifyImage s (qQuery (Logical.leafQuery l lf tree ends)) 35
      (fun t ans c=> t=completed s ans ∧ c=⟨35,826,6,1⟩) := by
  let p:=b1d00 s
  have ps:p.getReg .x10=src:=by change s.getReg .x2+32=src;rw [ss];rfl
  have pd:p.getReg .x12=sp:=ss
  have hq:=HashFrame.query6 p src _ ps rfl (by decide) (by decide) mem
  rw [←pack l lf tree ends bound] at hq
  have hv:=hashArgumentsValid_of p src sp 6 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have stem:=SimRun.steps_then (b1d00_steps s pc (by trivial))
    (SimRun.of_hash (b1d10_fetch p rfl) rfl hv hq)
  apply stem.then_steps_var (M:=30)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨30,42,completed s ans,by decide,return_steps _ rfl ((writeHash_getReg _ _ _).trans ss)
    ((writeHash_getReg _ _ _).trans out),rfl,rfl⟩

#print axioms restores
#print axioms final_state
end ShrincsGolfCandidate.Caps2833.Verify.LeafHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MergeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
abbrev sp : Word := 0xdffe70#64
abbrev src : Word := sp+232
abbrev dst : Word := sp+200
def query (w tree a b c d : Word) : Query := qBlock1 w tree a b c d 0 0
theorem logical (l level j tree left right : Nat) :
    query (.ofNat 64 (32+256*l+4096*level+65536*j)) (.ofNat 64 tree)
      (.ofNat 64 left) (.ofNat 64 (left/2^64)) (.ofNat 64 right) (.ofNat 64 (right/2^64))
      =Logical.mergeQuery l level j tree left right := by
  unfold query Logical.mergeQuery Logical.oneBlock qBlock1
  apply congrArg (fun x : BitVec 512=>(⟨0,x⟩ : Query))
  unfold packWords
  apply congrArg (BitVec.ofNat 512)
  simp [Fin.sum_univ_succ,BitVec.toNat_ofNat,Logical.packWords]
  ring

def leftLo (s : MachineState) := s.getReg .x10
def leftHi (s : MachineState) := s.getReg .x12 ||| s.getReg .x11
def rightLo (s : MachineState) := s.getReg .x5
def rightHi (s : MachineState) := s.getReg .x28 ||| s.getReg .x7

abbrev evenPre (s : MachineState) := b18e4 (b18b4 s)
def evenQuery (s : MachineState) := query (s.getReg .x29) (s.getReg .x18) (leftLo s) (leftHi s) (rightLo s) (rightHi s)

theorem even_head (s : MachineState) (pc : s.pc=0x18b4#64) (ss : s.getReg .x2=sp) :
    SimRun verifyImage s (qQuery (evenQuery s)) 15 (fun t ans cost=>
       t=writeHash (evenPre s) ans ∧ cost=⟨15,144,1,1⟩) := by
  have b:=b18b4_steps s pc (by simp [Result.obligs,b18b4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have st:(b18b4 s).getReg .x2=sp:=ss
  have d:=b18e4_steps (b18b4 s) rfl (by trivial)
  have ps:(evenPre s).getReg .x10=src:=by change s.getReg .x2+232#64=src;rw [ss];rfl
  have pd:(evenPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  have hv:=hashArgumentsValid_of (evenPre s) src dst 1 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq:hashInput (evenPre s)=evenQuery s:=by
    apply hashInput_eq_qBlock1 (evenPre s) src ps rfl (by decide) (by decide)
    all_goals simp [evenPre,b18b4,b18e4,b18b4Sym.res,b18e4Sym.res,Result.toState_getMem,
      Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,
      ss,leftLo,leftHi,rightLo,rightHi] <;>rfl
  apply (SimRun.steps_then (b.trans d) (SimRun.of_hash (b18ec_fetch (evenPre s) rfl) rfl hv hq)).conseq (by decide)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,rfl⟩
abbrev oddPre (s : MachineState) := b19d0 (b19a0 s)
def oddQuery (s : MachineState) := query (s.getReg .x29) (s.getReg .x18) (rightLo s) (rightHi s) (leftLo s) (leftHi s)

theorem odd_head (s : MachineState) (pc : s.pc=0x19a0#64) (ss : s.getReg .x2=sp) :
    SimRun verifyImage s (qQuery (oddQuery s)) 15 (fun t ans cost=>
       t=writeHash (oddPre s) ans ∧ cost=⟨15,144,1,1⟩) := by
  have b:=b19a0_steps s pc (by simp [Result.obligs,b19a0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have st:(b19a0 s).getReg .x2=sp:=ss
  have d:=b19d0_steps (b19a0 s) rfl (by trivial)
  have ps:(oddPre s).getReg .x10=src:=by change s.getReg .x2+232#64=src;rw [ss];rfl
  have pd:(oddPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  have hv:=hashArgumentsValid_of (oddPre s) src dst 1 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq:hashInput (oddPre s)=oddQuery s:=by
    apply hashInput_eq_qBlock1 (oddPre s) src ps rfl (by decide) (by decide)
    all_goals simp [oddPre,b19a0,b19d0,b19a0Sym.res,b19d0Sym.res,Result.toState_getMem,
      Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,
      ss,leftLo,leftHi,rightLo,rightHi] <;>rfl
  apply (SimRun.steps_then (b.trans d) (SimRun.of_hash (b19d8_fetch (oddPre s) rfl) rfl hv hq)).conseq (by decide)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,rfl⟩
#print axioms even_head
#print axioms odd_head
end ShrincsGolfCandidate.Caps2833.Verify.MergeCall
end
