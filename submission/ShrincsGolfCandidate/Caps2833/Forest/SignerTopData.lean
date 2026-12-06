import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBlocks0
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
abbrev sp : Word := 0xdffea0#64
abbrev w (n:Nat) : Word := .ofNat 64 n
abbrev bank (i:Nat) : Word := w (0x680000+24*i)
abbrev opening (j:Nat) : Word := w (0x190000+24*(49+j))
def NodeMem (s:MachineState) (a:Word) (top:Bool) (x:Nat) : Prop :=
  s.getMem a=nodeLo x ∧ s.getMem (a+8)=mid x top ∧ s.getMem (a+16)=hp x top
def frameRanges : List (Nat×Nat) := [(0x1080,0x10a0),(0x190498,0x1904f8),(0x680000,0x680180),(0xdffea0,0xdfff98)]
def savedValue (saved:Saved) (i:Nat) := ((saved.find? (fun p=>p.1=i)).map Prod.snd).getD 0
structure Header (s:MachineState) : Prop where
  stack : s.getReg .x2=sp
  salt : s.getReg .x19=0x10a0#64
  fs : s.getReg .x20=0x1b00d8#64
structure Fixed (s:MachineState) : Prop extends Header s where
  dst : s.getReg .x15=0x190000#64
  bankp : s.getReg .x16=0x680000#64
  heightp : s.getReg .x13=0x1b0000#64
  stride : s.getReg .x14=24#64
  divisor : s.getReg .x17=36079#64
  factor : s.getReg .x6=22193#64
  one : s.getReg .x7=1#64
def fixedRegs : List Reg := [.x2,.x19,.x20,.x15,.x16,.x13,.x14,.x17,.x6,.x7]
theorem Fixed.keep {s t : MachineState} (f:Fixed s) (h:∀i∈fixedRegs,t.getReg i=s.getReg i):Fixed t := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;>first
  |exact (h _ (by decide)).trans f.stack
  |exact (h _ (by decide)).trans f.salt
  |exact (h _ (by decide)).trans f.fs
  |exact (h _ (by decide)).trans f.dst
  |exact (h _ (by decide)).trans f.bankp
  |exact (h _ (by decide)).trans f.heightp
  |exact (h _ (by decide)).trans f.stride
  |exact (h _ (by decide)).trans f.divisor
  |exact (h _ (by decide)).trans f.factor
  |exact (h _ (by decide)).trans f.one
def RawAt (s:MachineState) (x:BitVec 256) : Prop := ∀ i:Fin 4,s.getMem (sp+w (32+8*i.val))=wordAt x i.val
def LastAt (s:MachineState) (x:BitVec 256) : Prop := ∀ i:Fin 4,s.getMem (sp+w (24-8*i.val))=wordAt x i.val
def Claim (s:MachineState) (x:BitVec 256) : Prop := ∀i:Fin 4,Signer.wordAt s (0x1080+8*i.val) (x.toNat/2^(64*i.val))
def TopRun : Prop := ∀(d:Decoded)(vs:Array Nat)(saved:Saved)(s:MachineState),
  s.pc=0x3410 → Header s → DecodedState s d → d.owner<2^(3+d.route.toNat) →
  (∀i, i<2^(3+d.route.toNat) → NodeMem s (bank i) false (vs[i]?.getD 0)) →
  (∀i,i<49 → Signer.forestOpenedAt s i (savedValue saved i)) →
  SimRun signImage s (topBuild (fun q => (HashSpec.query q : OracleComp HashSpec (BitVec 256))) d 0 vs saved (3+d.route.toNat)) 2300
    (fun t o c=> t.pc=0x35f0 ∧ t.getReg .x2=sp ∧ t.getReg .x10=0 ∧ Claim t o.1 ∧
      (∀i,i<52+d.route.toNat → Signer.forestOpenedAt t i (savedValue o.2 i)) ∧
      MemEqOutside frameRanges s t ∧ c.calls=2^(3+d.route.toNat)-1 ∧ c.blocks=c.calls ∧
      c.steps≤c.cycles ∧ c.cycles≤5000)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem claim_mem (s:MachineState) (f:Header s) (q:Word) :
 (b35cc s).getMem q=
 (if q=0x1098#64 then s.getMem sp else if q=0x1090#64 then s.getMem (sp+8) else
  if q=0x1088#64 then s.getMem (sp+16) else if q=0x1080#64 then s.getMem (sp+24) else s.getMem q) := by
 simp only [b35cc,Result.toState_getMem,b35ccSym.res,memEval,Addr.eval,E.eval,BinOp.eval,f.stack,f.salt]
 rfl
theorem save_claim (s:MachineState) (pc:s.pc=0x35cc#64) (f:Header s) (x:BitVec 256) (last:LastAt s x):
 let t:=b35cc s
 Steps signImage s 9 9 t ∧ t.pc=0x35f0#64 ∧ t.getReg .x2=sp ∧ t.getReg .x10=0 ∧ Claim t x ∧
 MemEqOutside [(0x1080,0x10a0)] s t := by
 refine ⟨b35cc_steps s pc ?_,rfl,f.stack,rfl,?_,?_⟩
 · simp [Result.obligs,b35ccSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,f.stack,f.salt,sp] <;> decide
 · intro i
   have word_eq : wordAt x i.val=w (x.toNat/2^(64*i.val)) := by
     apply BitVec.eq_of_toNat_eq
     simp only [wordAt,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,w]
   change (b35cc s).getMem (w (0x1080+8*i.val)) = w _
   rw [←word_eq,claim_mem s f]
   fin_cases i <;> first|exact last 0|exact last 1|exact last 2|exact last 3
 · intro q out
   have far:=out (0x1080,0x10a0) (by simp)
   have ne (v:Word) (hv:0x1080≤v.toNat ∧ v.toNat<0x10a0):q≠v:=by intro e;rw [e] at far;omega
   rw [claim_mem s f,if_neg (ne _ (by decide)),if_neg (ne _ (by decide)),if_neg (ne _ (by decide)),if_neg (ne _ (by decide))]
#print axioms save_claim
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
abbrev Facts := List (Reg×Word)
def Facts.read : Facts → Reg → Option Word
 | [],_ => none
 | (k,a)::tail,r => if k=r then some a else Facts.read tail r
def Holds (s:MachineState) (f:Facts) : Prop := ∀r a, f.read r=some a → s.getReg r=a
theorem holds_nil (s:MachineState) : Holds s [] := by intro r a h;cases h
theorem holds_cons {s:MachineState} {f:Facts} {r:Reg} {a:Word} (h:s.getReg r=a) (t:Holds s f):
 Holds s ((r,a)::f) := by
 intro u b e
 by_cases eq:r=u
 · subst u;simpa [Facts.read] using h.trans (Option.some.inj (by simpa [Facts.read] using e))
 · apply t u b;simpa [Facts.read,Ne.symm eq,eq] using e
def evaluate (f:Facts) : E→Option Word
 | .c a=>some a
 | .reg r=>f.read r
 | .ld _=>none
 | .un op e=>(evaluate f e).map op.eval
 | .bin op a b=>do return op.eval (←evaluate f a) (←evaluate f b)
 | .ite op a b yes no=>do
   if op.eval (←evaluate f a) (←evaluate f b) then evaluate f yes else evaluate f no

theorem evaluate_sound (s:MachineState) (f:Facts) (h:Holds s f) (e:E) :
 ∀v,evaluate f e=some v→e.eval s=v := by
 induction e with
 | c a=>simp [evaluate,E.eval]
 | reg r=>exact h r
 | ld x _=>simp [evaluate]
 | un op x ih=>
   intro v hv;cases h1:evaluate f x with
   |none=>simp [evaluate,h1] at hv
   |some a=>simpa [E.eval,ih a h1] using (show op.eval a=v from by simpa [evaluate,h1] using hv)
 | bin op x y ih jh=>
   intro v hv;cases a:evaluate f x <;> cases b:evaluate f y <;> simp [evaluate,a,b] at hv
   simpa [E.eval,ih _ a,jh _ b] using hv
 | ite op x y yes no ih jh yh nh=>
   intro v hv;cases a:evaluate f x <;> cases b:evaluate f y <;> simp [evaluate,a,b] at hv
   simp only [E.eval,ih _ a,jh _ b]
   split at hv <;>rename_i test
   · rw [if_pos test];exact yh _ hv
   · rw [if_neg test];exact nh _ hv

def addrValue (f:Facts) (a:Addr) : Option Word :=
  (match a.base with | none=>some 0 | some e=>evaluate f e).map (fun b=>b+a.off)
theorem addr_sound (s:MachineState) (f:Facts) (h:Holds s f) (a:Addr) :
 ∀v,addrValue f a=some v→a.eval s=v := by
 rcases a with ⟨_|e,o⟩
 · simp [addrValue,Addr.eval]
 · intro v hv;cases eq:evaluate f e with
   |none=>simp [addrValue,eq] at hv
   |some b=>simpa [Addr.eval,evaluate_sound s f h e b eq] using (show b+o=v from by simpa [addrValue,eq] using hv)
def checkOb (f:Facts) : Oblig→Bool
 | .valid a k=>(addrValue f a).any (accessValid · k)
 | .align8 e=>(evaluate f e).any (fun b=>b.toNat%8==0)
 | .ne a b=>((addrValue f a).bind (fun x=>(addrValue f b).map (fun y=>x != y))).getD false
theorem checkOb_sound (s:MachineState) (f:Facts) (h:Holds s f) (o:Oblig) : checkOb f o=true → o.holds s := by
 intro ho
 cases o with
 |valid a k=>
   cases eq:addrValue f a <;>simp [checkOb,eq] at ho
   simpa [Oblig.holds,addr_sound s f h a _ eq] using ho
 |align8 a=>
   cases eq:evaluate f a <;>simp [checkOb,eq] at ho
   simpa [Oblig.holds,evaluate_sound s f h a _ eq] using ho
 |ne a b=>
   cases eq:addrValue f a <;>cases er:addrValue f b <;>simp [checkOb,eq,er] at ho
   simpa [Oblig.holds,addr_sound s f h a _ eq,addr_sound s f h b _ er] using ho
theorem valid (s:MachineState) (f:Facts) (h:Holds s f) (r:Result) (hr:r.st.obl.all (checkOb f)=true):r.obligs s :=
 (Oblig.all_iff s _).mpr (fun o ho=>checkOb_sound s f h o (List.all_eq_true.mp hr o ho))
theorem regval (s:MachineState) (f:Facts) (h:Holds s f) (r:Result) (i:Reg) (v:Word)
 (hv:evaluate f (r.st.regs.get i)=some v) : (r.toState s).getReg i=v := by rw [Result.toState_getReg];exact evaluate_sound s f h _ v hv
theorem pcval (s:MachineState) (f:Facts) (h:Holds s f) (r:Result) (v:Word)
 (hv:evaluate f r.pc=some v) : (r.toState s).pc=v := evaluate_sound s f h _ v hv
#print axioms valid
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignerTop
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure RunBlock where
 pc:Word
 cost:Nat×Nat
 result:Result
 run:∀s:MachineState,s.pc=pc → result.obligs s → Steps signImage s cost.1 cost.2 (result.toState s)
 mem:result.st.mem=[]
structure Scalar where
 pc:Word
 facts:Facts
structure Match (s:MachineState) (x:Scalar):Prop where
 pc:s.pc=x.pc
 regs:Holds s x.facts
def regs : List Reg := [.x1,.x2,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def collect (f:Facts) (r:Result) (rs:List Reg):Facts:=
 rs.filterMap (fun i=>(evaluate f (r.st.regs.get i)).map (fun v=>(i,v)))
theorem collect_sound (s:MachineState) (f:Facts) (h:Holds s f) (r:Result) (rs:List Reg):
 Holds (r.toState s) (collect f r rs) :=by
 induction rs with
 |nil=>exact holds_nil _
 |cons i tail ih=>
  cases eq:evaluate f (r.st.regs.get i) with
  |none=>simpa [collect,List.filterMap_cons,eq] using ih
  |some v=>simpa [collect,List.filterMap_cons,eq] using holds_cons (regval s _ h r i v eq) ih
def advance (b:RunBlock) (x:Scalar):Option Scalar:=do
 guard (b.pc=x.pc)
 guard (b.result.st.obl.all (checkOb x.facts))
 let next←evaluate x.facts b.result.pc
 return ⟨next,collect x.facts b.result regs⟩
theorem advance_valid (s:MachineState) (x y:Scalar) (m:Match s x) (b:RunBlock) (h:advance b x=some y):
 ∃t,Steps signImage s b.cost.1 b.cost.2 t ∧ Match t y ∧ ∀q,t.getMem q=s.getMem q:=by
 by_cases pc:b.pc=x.pc
 · by_cases ob:b.result.st.obl.all (checkOb x.facts)=true
   · cases e:evaluate x.facts b.result.pc with
     |none=>simp [advance,pc,ob,e] at h
     |some target=>
       simp [advance,pc,ob,e] at h;subst y
       refine ⟨_,b.run s (m.pc.trans pc.symm) (valid s x.facts m.regs _ ob),
        ⟨pcval s _ m.regs b.result _ e,collect_sound s _ m.regs _ _⟩,?_⟩
       intro q;rw [Result.toState_getMem,b.mem];rfl
   · simp [advance,pc,ob] at h
 · simp [advance,pc] at h
def executePlan (bs:List RunBlock) (x:Scalar):Option Scalar:=bs.foldlM (fun st b=>advance b st) x
abbrev time (bs:List RunBlock) (f:RunBlock→Nat):Nat:=(bs.map f).sum
theorem plan_valid (bs:List RunBlock) (x y:Scalar) (s:MachineState) (m:Match s x) (h:executePlan bs x=some y):
 ∃t,Steps signImage s (time bs (·.cost.1)) (time bs (·.cost.2)) t ∧ Match t y ∧ ∀q,t.getMem q=s.getMem q:=by
 induction bs generalizing x y s with
 |nil=>have eq:x=y:=Option.some.inj h;subst y;exact ⟨s,.refl _,m,fun _=>rfl⟩
 |cons b bs ih=>
  cases eq:advance b x with
  |none=>simp [executePlan,List.foldlM_cons,eq] at h
  |some z=>
    have h':executePlan bs z=some y:=by simpa [executePlan,List.foldlM_cons,eq] using h
    obtain ⟨u,A,pu,mu⟩:=advance_valid s _ _ m b eq
    obtain ⟨t,B,pt,mt⟩:=ih z y u pu h'
    exact ⟨t,A.trans B,pt,fun q=>(mt q).trans (mu q)⟩
#print axioms plan_valid
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignerTop
open F5_2871.Machine.Rv F5_2871.Machine.Base Forest.SignerRows.Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def confirms (f:Facts) (ys:Facts):Bool:=ys.all (fun kv=>f.read kv.1==some kv.2)
theorem confirms_sound {s:MachineState} (f ys:Facts) (m:Holds s f) (h:confirms f ys=true):Holds s ys:=by
 induction ys with
 |nil=>exact holds_nil _
 |cons kv tail ih=>
  rcases kv with ⟨r,v⟩
  have eq:=List.all_eq_true.mp h (r,v) (by simp)
  have tailOk:confirms f tail=true:=List.all_eq_true.mpr (fun k hk=>List.all_eq_true.mp h k (List.mem_cons_of_mem _ hk))
  exact holds_cons (m r v (eq_of_beq eq)) (ih tailOk)
def cert (bs:List RunBlock) (x y:Scalar):Bool:=(executePlan bs x).any (fun o=>o.pc==y.pc && confirms o.facts y.facts)
theorem cert_valid (bs:List RunBlock) (x y:Scalar) (s:MachineState) (pr:Match s x) (h:cert bs x y=true):
 ∃t,Steps signImage s (time bs (·.cost.1)) (time bs (·.cost.2)) t ∧ Match t y ∧ ∀q,t.getMem q=s.getMem q:=by
 cases e:executePlan bs x with
 |none=>simp [cert,e] at h
 |some o=>
  have chk:o.pc=y.pc ∧ confirms o.facts y.facts=true:=by simpa [cert,e] using h
  obtain ⟨t,A,m,eq⟩:=plan_valid bs x o s pr e
  exact ⟨t,A,⟨m.pc.trans chk.1,confirms_sound _ _ m.regs chk.2⟩,eq⟩
def u3308 : RunBlock := ⟨0x3308#64,(7,7),b3308Sym.res,b3308_steps,rfl⟩
def u3324 : RunBlock := ⟨0x3324#64,(3,3),b3324Sym.res,b3324_steps,rfl⟩
def u3330 : RunBlock := ⟨0x3330#64,(3,3),b3330Sym.res,b3330_steps,rfl⟩
def u333c : RunBlock := ⟨0x333c#64,(1,1),b333cSym.res,b333c_steps,rfl⟩
def u3340 : RunBlock := ⟨0x3340#64,(2,2),b3340Sym.res,b3340_steps,rfl⟩
def u3348 : RunBlock := ⟨0x3348#64,(1,1),b3348Sym.res,b3348_steps,rfl⟩
def u3350 : RunBlock := ⟨0x3350#64,(2,2),b3350Sym.res,b3350_steps,rfl⟩
def u3358 : RunBlock := ⟨0x3358#64,(2,2),b3358Sym.res,b3358_steps,rfl⟩
def u3360 : RunBlock := ⟨0x3360#64,(2,2),b3360Sym.res,b3360_steps,rfl⟩
def u3368 : RunBlock := ⟨0x3368#64,(1,1),b3368Sym.res,b3368_steps,rfl⟩
def u336c : RunBlock := ⟨0x336c#64,(2,2),b336cSym.res,b336c_steps,rfl⟩
def u3374 : RunBlock := ⟨0x3374#64,(1,1),b3374Sym.res,b3374_steps,rfl⟩
def u3390 : RunBlock := ⟨0x3390#64,(1,1),b3390Sym.res,b3390_steps,rfl⟩
def u3394 : RunBlock := ⟨0x3394#64,(1,1),b3394Sym.res,b3394_steps,rfl⟩
def u339c : RunBlock := ⟨0x339c#64,(1,1),b339cSym.res,b339c_steps,rfl⟩
def u33a0 : RunBlock := ⟨0x33a0#64,(1,1),b33a0Sym.res,b33a0_steps,rfl⟩
def u33a4 : RunBlock := ⟨0x33a4#64,(9,12),b33a4Sym.res,b33a4_steps,rfl⟩
def u33c8 : RunBlock := ⟨0x33c8#64,(7,7),b33c8Sym.res,b33c8_steps,rfl⟩
def u340c : RunBlock := ⟨0x340c#64,(1,1),b340cSym.res,b340c_steps,rfl⟩
#print axioms cert_valid
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def sibling (o j:Nat):Nat:=(o>>>j)^^^1
def layerFacts (j n o:Nat):Facts := [(.x10,w o),(.x29,w (j+(n+1))),(.x30,w (n+1)),(.x14,24#64),(.x16,0x680000#64)]
private theorem layer_certificate : ∀j n:Fin 4, ∀o:Fin 16,
 let f:=layerFacts j.val n.val o.val
 evaluate f (b3448Sym.res.st.regs.get .x10)=some (bank (sibling o.val j.val)) ∧
 evaluate f (b3448Sym.res.st.regs.get .x12)=some (w (49+j.val) <<< 32) := by decide +kernel
theorem level_address (s:MachineState) (p:s.pc=0x3448#64) (f:Fixed s) (j n:Fin 4) (o:Fin 16)
 (own:s.getReg .x10=w o.val) (nn:s.getReg .x30=w (n.val+1)) (h:s.getReg .x29=w (j.val+(n.val+1))):
 let t:=b3448 s
 Steps signImage s 9 12 t ∧ t.pc=0x346c#64 ∧ t.getReg .x10=bank (sibling o.val j.val) ∧
 t.getReg .x12=w (49+j.val) <<< 32 ∧ RegsPreserved [.x10,.x11,.x12] s t ∧ ∀q,t.getMem q=s.getMem q := by
 have hs:Holds s (layerFacts j.val n.val o.val):=holds_cons own (holds_cons h (holds_cons nn (holds_cons f.stride (holds_cons f.bankp (holds_nil _)))))
 have cert:=layer_certificate j n o
 exact ⟨b3448_steps s p (by trivial),rfl,regval s _ hs _ _ _ cert.1,regval s _ hs _ _ _ cert.2,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
def pairFacts (n i:Nat) : Facts := [(.x31,w i),(.x8,w (20+256*n)),(.x14,24#64),(.x16,0x680000#64)]
private theorem pair_certificate : ∀n:Fin 4,∀i:Fin 8,
 let f:=pairFacts n.val i.val
 evaluate f (b34acSym.res.st.regs.get .x11)=some (bank (2*i.val)) ∧
 evaluate f (b34acSym.res.st.regs.get .x5)=some (bank (2*i.val+1)) ∧
 evaluate f (b34acSym.res.st.regs.get .x18)=some (w (20+256*n.val+4096*i.val)) ∧
 evaluate f (b34acSym.res.st.regs.get .x9)=some (w i.val <<< 32) := by decide +kernel
theorem pair_address (s:MachineState) (p:s.pc=0x34ac#64) (f:Fixed s) (n:Fin 4) (i:Fin 8)
 (ix:s.getReg .x31=w i.val) (tag:s.getReg .x8=w (20+256*n.val)):
 let t:=b34ac s
 Steps signImage s 13 19 t ∧ t.pc=0x34e0#64 ∧ t.getReg .x11=bank (2*i.val) ∧
 t.getReg .x5=bank (2*i.val+1) ∧ t.getReg .x18=w (20+256*n.val+4096*i.val) ∧
 t.getReg .x9=w i.val <<< 32 ∧ RegsPreserved [.x5,.x9,.x10,.x11,.x18] s t ∧ ∀q,t.getMem q=s.getMem q := by
 have hs:Holds s (pairFacts n.val i.val):=holds_cons ix (holds_cons tag (holds_cons f.stride (holds_cons f.bankp (holds_nil _))))
 obtain ⟨l,r,v,k⟩:=pair_certificate n i
 exact ⟨b34ac_steps s p (by trivial),rfl,regval s _ hs _ _ _ l,regval s _ hs _ _ _ r,regval s _ hs _ _ _ v,regval s _ hs _ _ _ k,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
#print axioms pair_address
#print axioms level_address
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem enter (s:MachineState) (p:s.pc=0x3410#64) (env:Header s) (r:Bool)
 (height:s.getWord32 0x1b0000#64=.ofNat 32 (3+r.toNat)):
 ∃t,Steps signImage s 11 11 t ∧ t.pc=0x343c#64 ∧ Fixed t ∧ t.getReg .x30=w (3+r.toNat) ∧ ∀q,t.getMem q=s.getMem q := by
 let a:=b3410 s
 let b:=b3414 a
 let c:=b3418 b
 let t:=b341c c
 have A:=b3410_steps s p (by trivial)
 have B:=b3414_steps a rfl (by change accessValid 0x1b0000#64 4=true;decide)
 have bp:b.pc=0x3418#64:=rfl
 have ht:b.getReg .x30=w (3+r.toNat):=by
   change (s.getWord32 0x1b0000#64).signExtend 64=_
   rw [height];cases r <;>rfl
 have C:=b3418_steps b bp (by trivial)
 have cpc:c.pc=0x341c#64:=by
   change (if !BitVec.slt 0#64 (b.getReg .x30) then _ else _)=_
   rw [ht];cases r <;>rfl
 have D:=b341c_steps c cpc (by trivial)
 exact ⟨t,((A.trans B).trans C).trans D,rfl,⟨⟨env.stack,env.salt,env.fs⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ht,fun _=>rfl⟩

theorem read_header (s:MachineState) (p:s.pc=0x343c#64) (f:Fixed s) (h n owner:Nat)
 (small:owner<16) (count:s.getReg .x30=w (n+1)) (hsmall:h<5)
 (height:s.getWord32 0x1b0000#64=.ofNat 32 h) (ow:s.getWord32 0x1b0004#64=.ofNat 32 owner):
 ∃t,Steps signImage s 3 3 t ∧ t.pc=0x3448#64 ∧ Fixed t ∧ t.getReg .x30=w (n+1) ∧
 t.getReg .x29=w h ∧ t.getReg .x28=w (n+1) ∧ t.getReg .x10=w owner ∧ ∀q,t.getMem q=s.getMem q := by
 let a:=b343c s
 let b:=b3440 a
 let t:=b3444 b
 have A:=b343c_steps s p (by rw [f.heightp];decide)
 have pc:a.pc=0x3440#64:=by change s.pc+4=_;rw [p];rfl
 have h29:a.getReg .x29=w h:=by
   change (s.getWord32 (s.getReg .x13+0#64)).zeroExtend 64=_
   rw [f.heightp,BitVec.add_zero,height]
   exact (show ∀z:Fin 5,(BitVec.ofNat 32 z.val).zeroExtend 64=w z.val by decide +kernel) ⟨h,hsmall⟩
 have B:=b3440_steps a pc (by trivial)
 have bpc:b.pc=0x3444#64:=rfl
 have fs:b.getReg .x20=0x1b00d8#64:=f.fs
 have C:=b3444_steps b bpc (by rw [fs];decide)
 have ownerW:t.getReg .x10=w owner:=by
   change (s.getWord32 (s.getReg .x20+signExtend12 3884#12)).signExtend 64=_
   rw [f.fs,show 0x1b00d8#64+signExtend12 3884#12=0x1b0004#64 by decide,ow]
   exact (show ∀z:Fin 16,(BitVec.ofNat 32 z.val).signExtend 64=w z.val by decide +kernel) ⟨owner,small⟩
 exact ⟨t,(A.trans B).trans C,rfl,⟨⟨f.stack,f.salt,f.fs⟩,f.dst,f.bankp,f.heightp,f.stride,f.divisor,f.factor,f.one⟩,count,h29,count,ownerW,fun _=>rfl⟩
#print axioms enter
#print axioms read_header
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def inRange (f:Facts) (lo hi:Nat) (p:Addr×E) : Bool := (addrValue f p.1).any (fun a=>decide (lo≤a.toNat ∧ a.toNat<hi))
theorem store_frame {s:MachineState} (f:Facts) (h:Holds s f) (r:Result) (lo hi:Nat)
 (ck:r.st.mem.all (inRange f lo hi)=true) : MemEqOutside [(lo,hi)] s (r.toState s) := by
 intro q outside
 apply r.toState_getMem_frame
 intro p hp
 have good:=List.all_eq_true.mp ck p hp
 cases eq:addrValue f p.1 with
 |none=>simp [inRange,eq] at good
 |some a=>
  have within:lo≤a.toNat ∧ a.toNat<hi:=by simpa [inRange,eq] using good
  rw [addr_sound s f h p.1 a eq]
  intro e;rw [e] at outside
  have far:=outside (lo,hi) (by simp)
  omega
theorem node_at_keep (s t:MachineState) (a:Word) (top:Bool) (x:Nat) (m:NodeMem s a top x)
 (hold:∀k:Fin 3,t.getMem (a+w (8*k.val))=s.getMem (a+w (8*k.val))):NodeMem t a top x :=
 ⟨(by simpa using (hold 0).trans (show s.getMem (a+w (8*(0:Fin 3).val))=_ from (by simpa using m.1))),
 (hold 1).trans m.2.1,(hold 2).trans m.2.2⟩
structure PairRegs (s:MachineState) (top:Bool) (x y:Nat) : Prop where
 xl:s.getReg .x21=nodeLo x
 xm:s.getReg .x10=mid x top
 xh:s.getReg .x12=hp x top
 yl:s.getReg .x22=nodeLo y
 ym:s.getReg .x11=mid y top
 yh:s.getReg .x5=hp y top
def readFacts (i:Nat):Facts := [(.x11,bank (2*i)),(.x5,bank (2*i+1))]
theorem read_pair (s:MachineState) (p:s.pc=0x34e0#64) (i:Fin 8) (top:Bool) (x y:Nat)
 (l:s.getReg .x11=bank (2*i.val)) (r:s.getReg .x5=bank (2*i.val+1))
 (lx:NodeMem s (bank (2*i.val)) top x) (ry:NodeMem s (bank (2*i.val+1)) top y):
 let t:=b34e0 s
 Steps signImage s 6 6 t ∧ t.pc=0x34f8#64 ∧ PairRegs t top x y ∧
 RegsPreserved [.x21,.x10,.x12,.x22,.x11,.x5] s t ∧ ∀q,t.getMem q=s.getMem q := by
 have hs:Holds s (readFacts i.val):=holds_cons l (holds_cons r (holds_nil _))
 have ck:∀i:Fin 8,b34e0Sym.res.st.obl.all (checkOb (readFacts i.val))=true:=by decide +kernel
 refine ⟨b34e0_steps s p (valid s _ hs _ (ck i)),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
 obtain ⟨a,b,c⟩:=lx
 obtain ⟨e,g,h⟩:=ry
 constructor <;>simp only [b34e0,Result.toState_getReg,b34e0Sym.res,RegFile.get,E.eval,BinOp.eval,l,r]
 all_goals first|exact a|exact b|exact c|exact e|exact g|exact h
#print axioms read_pair
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
inductive Origin where
 | reg (r:Reg)
 | ram (a:Word)
 | immediate (v:Word)
 deriving DecidableEq
def Origin.denote (s:MachineState) : Origin→Word
 | .reg r=>s.getReg r
 | .ram a=>s.getMem a
 | .immediate v=>v
def origin (f:Facts) (e:E) : Option Origin :=
 match e with
 | .reg r=>some (.reg r)
 | .ld a=>(evaluate f a).map .ram
 | e=>(evaluate f e).map .immediate
theorem origin_sound (s:MachineState) (f:Facts) (h:Holds s f) (e:E) (o:Origin)
 (ck:origin f e=some o) : e.eval s=o.denote s := by
 cases e with
 |reg r=>simp [origin] at ck;subst o;rfl
 |ld a=>
  cases eq:evaluate f a <;>simp [origin,eq] at ck
  subst o;simp only [E.eval,Origin.denote,evaluate_sound s f h a _ eq]
 |c a=>
  have t : (evaluate f (E.c a)).map Origin.immediate=some o:=ck
  cases eq:evaluate f (E.c a) <;>simp [eq] at t
  subst o;exact evaluate_sound s f h _ _ eq
 |un op x=>
  have t : (evaluate f (E.un op x)).map Origin.immediate=some o:=ck
  cases eq:evaluate f (E.un op x) <;>simp [eq] at t
  subst o;exact evaluate_sound s f h _ _ eq
 |bin op x y=>
  have t : (evaluate f (E.bin op x y)).map Origin.immediate=some o:=ck
  cases eq:evaluate f (E.bin op x y) <;>simp [eq] at t
  subst o;exact evaluate_sound s f h _ _ eq
 |ite cmp a b x y=>
  have t : (evaluate f (E.ite cmp a b x y)).map Origin.immediate=some o:=ck
  cases eq:evaluate f (E.ite cmp a b x y) <;>simp [eq] at t
  subst o;exact evaluate_sound s f h _ _ eq
def memoryOrigin (f:Facts) (q:Word) : SymMem→Option Origin
 | [] =>some (.ram q)
 | (key,e)::xs =>do
   let a←addrValue f key
   if q=a then origin f e else memoryOrigin f q xs
theorem memory_sound (s:MachineState) (f:Facts) (h:Holds s f) (q:Word) (xs:SymMem) :
 ∀o:Origin,memoryOrigin f q xs=some o → memEval s xs q=o.denote s := by
 induction xs with
 |nil=>simp [memoryOrigin,memEval,Origin.denote]
 |cons kv xs ih=>
  rcases kv with ⟨key,e⟩
  intro o ck
  cases eq:addrValue f key with
  |none=>simp [memoryOrigin,eq] at ck
  |some a=>
    unfold memEval
    rw [addr_sound s f h key a eq]
    by_cases ne:q=a
    · rw [if_pos ne];apply origin_sound s f h e o;simpa [memoryOrigin,eq,ne] using ck
    · rw [if_neg ne];apply ih;simpa [memoryOrigin,eq,ne] using ck
theorem memory_value (s:MachineState) (f:Facts) (hs:Holds s f) (r:Result) (q:Word) (o:Origin)
 (ck:memoryOrigin f q r.st.mem=some o) : (r.toState s).getMem q=o.denote s := memory_sound s f hs q _ _ ck
#print axioms memory_value
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev lastRange : List (Nat×Nat):=[(0xdffea0,0xdffec0)]
structure Received (s:MachineState) (x:BitVec 256):Prop where
 a:s.getReg .x10=wordAt x 0
 b:s.getReg .x11=wordAt x 1
 c:s.getReg .x12=wordAt x 2
 d:s.getReg .x5=wordAt x 3
theorem receive (s:MachineState) (p:s.pc=0x3554#64) (stack:s.getReg .x2=sp) (n:Fin 4)
 (nr:s.getReg .x30=w n.val) (x:BitVec 256) (raw:RawAt s x):
 let t:=b3554 s
 Steps signImage s 9 9 t ∧ t.pc=(if n.val=0 then 0x34a4#64 else 0x3578#64) ∧ LastAt t x ∧ Received t x ∧
 RegsPreserved [.x10,.x11,.x12,.x5] s t ∧ MemEqOutside lastRange s t := by
 let f:Facts:=[(.x2,sp)]
 have hs:Holds s f:=holds_cons stack (holds_nil _)
 have ck:∀i:Fin 4,memoryOrigin f (sp+w (24-8*i.val)) b3554Sym.res.st.mem=some (.ram (sp+w (32+8*i.val))):=by decide +kernel
 have pc':(b3554 s).pc=(if n.val=0 then 0x34a4#64 else 0x3578#64):=by
   change (if s.getReg .x30==0#64 then _ else _)=_
   rw [nr];fin_cases n <;>rfl
 refine ⟨b3554_steps s p (valid s _ hs b3554Sym.res (by decide +kernel)),pc',?_,?_,
   SymState.regsPreserved (by decide) s _,store_frame _ hs b3554Sym.res 0xdffea0 0xdffec0 (by decide +kernel)⟩
 · intro k;exact (memory_value s _ hs b3554Sym.res _ _ (ck k)).trans (raw k)
 · constructor <;>simp only [b3554,Result.toState_getReg,b3554Sym.res,RegFile.get,E.eval,BinOp.eval,stack]
   all_goals first|exact raw 0|exact raw 1|exact raw 2|exact raw 3

theorem project_regs (s:MachineState) (p:s.pc=0x3584#64) (f:Fixed s) (x:BitVec 256) (raw:Received s x):
 let t:=b3584 s
 Steps signImage s 11 23 t ∧ t.pc=0x35b0#64 ∧ t.getReg .x10=nodeLo (project true x) ∧
 t.getReg .x11=mid (project true x) true ∧ t.getReg .x12=hp (project true x) true ∧
 RegsPreserved [.x5,.x11,.x12] s t ∧ ∀q,t.getMem q=s.getMem q := by
 obtain ⟨a,b,c⟩:=Verify.ForestOuter.projected_merkle x
 have midRaw :
  (b3584 s).getReg .x11=((((s.getReg .x11)<<<16)>>>16) ||| (((rv64_remu
   ((rv64_remu (s.getReg .x5) (s.getReg .x17))*s.getReg .x6 + rv64_remu (s.getReg .x12) (s.getReg .x17)) (s.getReg .x17))<<<51)>>>3)):=by
   rw [BitVec.or_comm];rfl
 have hiRaw : (b3584 s).getReg .x12=(rv64_remu
   ((rv64_remu (s.getReg .x5) (s.getReg .x17))*s.getReg .x6+rv64_remu (s.getReg .x12) (s.getReg .x17)) (s.getReg .x17))>>>13:=rfl
 rw [raw.b,raw.c,raw.d,f.divisor,f.factor,BitVec.add_comm] at midRaw
 rw [raw.c,raw.d,f.divisor,f.factor,BitVec.add_comm] at hiRaw
 exact ⟨b3584_steps s p (by trivial),rfl,raw.a.trans a,midRaw.trans b,hiRaw.trans c,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
#print axioms receive
#print axioms project_regs
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
abbrev src : Word:=0xdfff58#64
structure Buffer (s:MachineState) (p tag x y:Nat) (top:Bool) : Prop where
 tagW:s.getMem src=w tag
 posW:s.getMem (src+8)=w p
 xl:s.getMem (src+16)=nodeLo x
 xm:s.getMem (src+24)=mid x top
 yl:s.getMem (src+32)=nodeLo y
 ym:s.getMem (src+40)=mid y top
 xh:s.getMem (src+48)=hp x top
 yh:s.getMem (src+56)=hp y top
abbrev reqRange : List (Nat×Nat) := [(0xdfff58,0xdfff98)]
def reqFacts : Facts:=[(.x2,sp),(.x20,0x1b00d8#64)]
theorem buffer_run (s:MachineState) (pc:s.pc=0x34f8#64) (f:Header s)
 (p tag x y:Nat) (top:Bool) (xs:PairRegs s top x y) (tagged:s.getReg .x18=w tag)
 (loc:s.getMem 0x1b00d8#64=w p) (flag:(s.getReg .x28==s.getReg .x29)=(!top)):
 let t:=Forest.SignerTop.Joined.b34f8 s
 Steps signImage s 10 10 t ∧ t.pc=(if top then 0x3520#64 else 0x3540#64) ∧
 Buffer t p tag x y top ∧ RegsPreserved [.x18] s t ∧ MemEqOutside reqRange s t := by
 have hs:Holds s reqFacts:=holds_cons f.stack (holds_cons f.fs (holds_nil _))
 have pc':(Forest.SignerTop.Joined.b34f8 s).pc=(if top then 0x3520#64 else 0x3540#64):=by
   change (if s.getReg .x28==s.getReg .x29 then _ else _)=_
   rw [flag];cases top <;>rfl
 refine ⟨Forest.SignerTop.Joined.b34f8_steps s pc (valid s _ hs Forest.SignerTop.Joined.b34f8Sym.res (by decide +kernel)),pc',?_,
   SymState.regsPreserved (st:=Forest.SignerTop.Joined.b34f8Sym.res.st) (by decide) s _,store_frame _ hs Forest.SignerTop.Joined.b34f8Sym.res 0xdfff58 0xdfff98 (by decide +kernel)⟩
 constructor <;> simp only [Forest.SignerTop.Joined.b34f8,Result.toState_getMem,Forest.SignerTop.Joined.b34f8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,
 f.stack,f.fs,tagged,loc,xs.xl,xs.xm,xs.xh,xs.yl,xs.ym,xs.yh] <;>rfl

theorem patch_run (s:MachineState) (pc:s.pc=0x3520#64) (f:Header s)
 (p tag x y:Nat) (xb:x<2^128) (yb:y<2^128) (xs:PairRegs s true x y) (buf:Buffer s p tag x y true):
 let t:=b3520 s
 Steps signImage s 8 8 t ∧ t.pc=0x3540#64 ∧ NodeWords t src p tag x y true ∧
 RegsPreserved [.x10,.x12,.x5] s t ∧ MemEqOutside reqRange s t := by
 have hs:Holds s reqFacts:=holds_cons f.stack (holds_cons f.fs (holds_nil _))
 refine ⟨b3520_steps s pc (valid s _ hs b3520Sym.res (by decide +kernel)),rfl,?_,SymState.regsPreserved (st:=b3520Sym.res.st) (by decide) s _,
   store_frame _ hs b3520Sym.res 0xdfff58 0xdfff98 (by decide +kernel)⟩
 obtain ⟨ta,po,xlo,_,ylo,_,_,_⟩:=buf
 simp [src] at ta po xlo ylo
 constructor <;>simp [b3520,Result.toState_getMem,b3520Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,f.stack,sp,src,
   xs.xm,xs.xh,xs.ym,xs.yh,ta,po,xlo,ylo,Outer.merge_middle x xb,Outer.merge_middle y yb,nodeHigh,
   BitVec.or_comm (mid x true),BitVec.or_comm (mid y true)]
#print axioms buffer_run
#print axioms patch_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev answer (s:MachineState) (x:BitVec 256):MachineState:=writeHash (b3540 s) x
abbrev answerRange : List (Nat×Nat):=[(0xdffec0,0xdffee0)]
theorem ask (s:MachineState) (pc:s.pc=0x3540#64) (f:s.getReg .x2=sp) (p tag x y:Nat) (top:Bool)
 (buf:NodeWords s src p tag x y top):
 SimRun signImage s (qQuery (nodeQuery p tag x y top)) 5
 (fun t ans c=> t=answer s ans ∧ c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 let t:=b3540 s
 have addr:t.getReg .x10=src:=by change s.getReg .x2+184#64=_;rw [f];rfl
 have dst:t.getReg .x12=0xdffec0#64:=by change s.getReg .x2+32#64=_;rw [f];rfl
 have vv:=hashArgumentsValid_of t src 0xdffec0#64 1 addr rfl dst (by decide) (by decide) (by decide) (by decide) (by decide)
 exact node_query_run (b3540_steps s pc (by trivial)) (b3550_fetch _ rfl) rfl vv p tag x y top addr rfl
   (by decide) (by decide) ⟨buf.tagWord,buf.position,buf.leftLow,buf.leftMiddle,buf.rightLow,buf.rightMiddle,buf.leftHigh,buf.rightHigh⟩
private theorem delivered (s:MachineState) (x:BitVec 256) (dst:s.getReg .x12=0xdffec0#64):
 RawAt (writeHash s x) x ∧ MemEqOutside answerRange s (writeHash s x) := by
 obtain ⟨a,b,c,d⟩:=writeHash_getMem_words s x
 rw [dst] at a b c d
 constructor
 · intro i;fin_cases i
   · exact a
   · exact b
   · exact c
   · exact d
 · intro q outside
   have far:=outside (0xdffec0,0xdffee0) (by decide)
   apply writeHash_getMem_ne <;>rw [dst] <;>intro e <;>rw [e] at far <;>norm_num at far

theorem answer_post (s:MachineState) (x:BitVec 256) (stack:s.getReg .x2=sp):
 (answer s x).pc=0x3554#64 ∧ RawAt (answer s x) x ∧ RegsPreserved [.x10,.x11,.x12,.x5] s (answer s x) ∧
 MemEqOutside answerRange s (answer s x) := by
 have dst:(b3540 s).getReg .x12=0xdffec0#64:=by change s.getReg .x2+32#64=_;rw [stack];rfl
 have delivered':=delivered (b3540 s) x dst
 refine ⟨(writeHash_pc _ _).trans rfl,delivered'.1,?_,fun q h=>delivered'.2 q h⟩
 intro i hi;rw [show (answer s x).getReg i=(b3540 s).getReg i from writeHash_getReg _ _ _]
 exact SymState.regsPreserved (st:=b3540Sym.res.st) (by decide) s _ i hi
#print axioms ask
#print axioms answer_post
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
def queryClobber : List Reg := [.x5,.x9,.x10,.x11,.x12,.x18,.x21,.x22]
abbrev hashFrame : List (Nat×Nat):=[(0xdffec0,0xdfff98)]
theorem header_keep {s t:MachineState} (f:Header s) (r:RegsPreserved queryClobber s t): Header t :=
 ⟨(r _ (by decide)).trans f.stack,(r _ (by decide)).trans f.salt,(r _ (by decide)).trans f.fs⟩
theorem fixed_keep {s t:MachineState} (f:Fixed s) (r:RegsPreserved queryClobber s t):Fixed t :=
 f.keep (by intro i hi;apply r;revert hi;cases i <;> decide)
theorem frame_widen {s t:MachineState} {r:List (Nat×Nat)} {lo hi:Nat} (m:MemEqOutside [(lo,hi)] s t)
  (far:∀q:Word,(∀x∈r,q.toNat<x.1 ∨ x.2≤q.toNat) → q.toNat<lo ∨ hi≤q.toNat):MemEqOutside r s t :=
 fun q h=>m q (fun x hx=>by rcases List.mem_singleton.mp hx with rfl;exact far q h)
theorem req_widen {s t:MachineState} (f:MemEqOutside reqRange s t) : MemEqOutside hashFrame s t :=
 frame_widen f (by intro q h;have :=h (0xdffec0,0xdfff98) (by decide);omega)
theorem out_widen {s t:MachineState} (f:MemEqOutside answerRange s t) : MemEqOutside hashFrame s t :=
 frame_widen f (by intro q h;have :=h (0xdffec0,0xdfff98) (by decide);omega)
theorem prepare (s:MachineState) (p:s.pc=0x34ac#64) (f:Fixed s) (n:Fin 4) (i:Fin 8)
 (pos x y:Nat) (top:Bool) (xb:top=true → x<2^128) (yb:top=true → y<2^128)
 (ix:s.getReg .x31=w i.val) (base:s.getReg .x8=w (20+256*n.val)) (loc:s.getMem 0x1b00d8#64=w pos)
 (flag:(s.getReg .x28==s.getReg .x29)=(!top)) (l:NodeMem s (bank (2*i.val)) top x) (r:NodeMem s (bank (2*i.val+1)) top y):
 ∃t,Steps signImage s (29+8*top.toNat) (35+8*top.toNat) t ∧ t.pc=0x3540#64 ∧
 NodeWords t src pos (20+256*n.val+4096*i.val) x y top ∧ RegsPreserved queryClobber s t ∧
 t.getReg .x9=w i.val<<<32 ∧ MemEqOutside reqRange s t := by
 obtain ⟨A,pa,al,ar,atg,ai,ra,ma⟩:=pair_address s p f n i ix base
 let a:=b34ac s
 have l':NodeMem a (bank (2*i.val)) top x:=l
 have r':NodeMem a (bank (2*i.val+1)) top y:=r
 obtain ⟨B,pb,xs,rb,mb⟩:=read_pair a pa i top x y al ar l' r'
 let b:=b34e0 a
 have rab:RegsPreserved queryClobber s b:=ra.trans rb (by decide) (by decide)
 have fb:=header_keep f.toHeader rab
 have fl:(b.getReg .x28==b.getReg .x29)=(!top):=by rw [rab _ (by decide : Reg.x28∉queryClobber),rab _ (by decide : Reg.x29∉queryClobber)];exact flag
 obtain ⟨C,pc,buf,rc,mc⟩:=buffer_run b pb fb pos _ x y top xs ((rb _ (by decide)).trans atg) loc fl
 let c:=Forest.SignerTop.Joined.b34f8 b
 have rabc:RegsPreserved queryClobber s c:=rab.trans rc (by decide) (by decide)
 have ri:c.getReg .x9=w i.val<<<32:=(rc _ (by decide)).trans ((rb _ (by decide)).trans ai)
 have mf:MemEqOutside reqRange s c:=fun q h=>(mc q h).trans ((mb _).trans (ma _))
 cases top with
 |false=>
  exact ⟨c,(A.trans B).trans C,pc,⟨buf.tagW,buf.posW,buf.xl,buf.xm,buf.yl,buf.ym,buf.xh,buf.yh⟩,rabc,ri,mf⟩
 |true=>
  have xc:PairRegs c true x y:=⟨xs.xl,xs.xm,xs.xh,xs.yl,xs.ym,xs.yh⟩
  obtain ⟨D,pd,buf',rd,md⟩:=patch_run c pc (header_keep f.toHeader rabc) pos _ x y (xb rfl) (yb rfl) xc buf
  exact ⟨b3520 c,((A.trans B).trans C).trans D,pd,buf',rabc.trans rd (by decide) (by decide),(rd _ (by decide)).trans ri,mf.trans md⟩

theorem issue (s:MachineState) (p:s.pc=0x34ac#64) (f:Fixed s) (n:Fin 4) (i:Fin 8)
 (pos x y:Nat) (top:Bool) (xb:top=true → x<2^128) (yb:top=true → y<2^128)
 (ix:s.getReg .x31=w i.val) (base:s.getReg .x8=w (20+256*n.val)) (loc:s.getMem 0x1b00d8#64=w pos)
 (flag:(s.getReg .x28==s.getReg .x29)=(!top)) (l:NodeMem s (bank (2*i.val)) top x) (r:NodeMem s (bank (2*i.val+1)) top y):
 SimRun signImage s (qQuery (nodeQuery pos (20+256*n.val+4096*i.val) x y top)) 42
 (fun t ans fee=> t.pc=0x3554#64 ∧ RawAt t ans ∧ RegsPreserved queryClobber s t ∧ t.getReg .x9=w i.val<<<32 ∧
   MemEqOutside hashFrame s t ∧ fee=⟨34+8*top.toNat,39+8*top.toNat+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 obtain ⟨a,A,ap,buf,ra,ix',ma⟩:=prepare s p f n i pos x y top xb yb ix base loc flag l r
 have stack:=(ra _ (by decide : Reg.x2∉queryClobber)).trans f.stack
 have e:=ask a ap stack pos _ x y top buf
 apply (SimRun.steps_then A e).conseq (by cases top <;>decide)
 rintro t ans fee ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
 obtain ⟨pc,raw,rr,mr⟩:=answer_post a ans stack
 exact ⟨pc,raw,ra.trans rr (by decide) (by decide),(rr _ (by decide)).trans ix',
   (req_widen ma).trans (out_widen mr),by cases top <;>rfl⟩
#print axioms issue
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Joined
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def siblingFacts (j n z:Nat):Facts:=[(.x10,bank z),(.x12,w (49+j) <<< 32),(.x14,24#64),(.x15,0x190000#64),(.x30,w (n+1))]
def slotRange (j:Nat):List (Nat×Nat):=[(0x190000+24*(49+j),0x190000+24*(49+j)+24)]
private theorem certificate : ∀j n:Fin 4,∀z:Fin 16,
 let f:=siblingFacts j.val n.val z.val
 let r:=b346cSym.res
 r.st.obl.all (checkOb f)=true ∧ r.st.mem.all (inRange f (0x190000+24*(49+j.val)) (0x190000+24*(49+j.val)+24))=true ∧
 (∀k:Fin 3,memoryOrigin f (opening j.val+w (8*k.val)) r.st.mem=some (.ram (bank z.val+w (8*k.val)))) ∧
 evaluate f (r.st.regs.get .x30)=some (w n.val) ∧ evaluate f (r.st.regs.get .x8)=some (w (20+256*n.val)) := by decide +kernel
theorem save_sibling (s:MachineState) (p:s.pc=0x346c#64) (f:Fixed s) (j n:Fin 4) (z:Fin 16) (x:Nat)
 (ptr:s.getReg .x10=bank z.val) (dst:s.getReg .x12=w (49+j.val) <<< 32) (rem:s.getReg .x30=w (n.val+1))
 (value:NodeMem s (bank z.val) (decide (0<j.val)) x):
 let t:=b346c s
 Steps signImage s 14 17 t ∧ t.pc=0x34ac#64 ∧ t.getReg .x30=w n.val ∧ t.getReg .x31=0#64 ∧
 t.getReg .x8=w (20+256*n.val) ∧ NodeMem t (opening j.val) (decide (0<j.val)) x ∧
 RegsPreserved [.x10,.x11,.x12,.x31,.x30,.x8] s t ∧ MemEqOutside (slotRange j.val) s t := by
 have hs:Holds s (siblingFacts j.val n.val z.val):=holds_cons ptr (holds_cons dst (holds_cons f.stride (holds_cons f.dst (holds_cons rem (holds_nil _)))))
 obtain ⟨v,m,e,nr,tag⟩:=certificate j n z
 let t:=b346c s
 have mem (k:Fin 3):t.getMem (opening j.val+w (8*k.val))=s.getMem (bank z.val+w (8*k.val)):=memory_value s _ hs b346cSym.res _ _ (e k)
 have zero (u:Word):u+w (8*(0:Fin 3).val)=u:=BitVec.add_zero _
 have m0:=mem 0
 rw [zero,zero] at m0
 exact ⟨b346c_steps s p (valid s _ hs _ v),rfl,regval s _ hs _ _ _ nr,rfl,regval s _ hs _ _ _ tag,
 ⟨m0.trans value.1,(mem 1).trans value.2.1,(mem 2).trans value.2.2⟩,SymState.regsPreserved (by decide) s _,
 store_frame _ hs _ _ _ m⟩
theorem node_open (s:MachineState) (j:Fin 4) (x:Nat)
 (h:NodeMem s (opening j.val) (decide (0<j.val)) x):Signer.forestOpenedAt s (49+j.val) x := by
 fin_cases j <;>exact h
#print axioms save_sibling
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end
