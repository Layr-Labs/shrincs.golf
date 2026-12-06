import ShrincsGolfCandidate.Caps2833.Forest.SignerTopData
import ShrincsGolfCandidate.Caps2833.Forest.InnerSideChain
import ShrincsGolfCandidate.Caps2833.Forest.SignFees
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopStore
import ShrincsGolfCandidate.Caps2833.Signer.SignReadOnly
import ShrincsGolfCandidate.Caps2833.Forest.TreeFrameABI
import ShrincsGolfCandidate.Caps2833.Forest.Fees
import ShrincsGolfCandidate.Caps2833.Forest.DigitFacts
import ShrincsGolfCandidate.Caps2833.Forest.PublicOuterFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_nil holds_cons)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def constants : Facts:=[(.x19,0x10a0#64),(.x20,0x1b00d8#64),(.x2,0xdffea0#64),(.x24,6144#64),(.x25,0x680000#64),(.x26,4#64),(.x27,5#64)]
def rowConst (r:Fin 12):Facts:=(.x21,w (12-r.val))::constants
def rowIn (r:Fin 12):Scalar:=⟨0x3330#64,(.x10,w r.val)::rowConst r⟩
def cut (pc:Word) (r:Fin 12) (n:Nat) (extra:Facts:=[]):Scalar:=⟨pc,extra++[(.x8,w r.val),(.x22,w n)]++rowConst r⟩
def branchPath (r:Fin 12):List RunBlock:=
 if r.val=0 then [u3330,u333c,u3394]
 else if r.val=1 then [u3330,u333c,u3340,u3348]
 else if r.val≤4 then [u3330,u333c,u3340]
 else if r.val=5 then [u3330,u3360,u3368,u336c]
 else if r.val=11 then [u3330,u3360,u336c,u3374]
 else [u3330,u3360,u3368]
def branched (r:Fin 12):Scalar:=
 if r.val=0 then cut 0x3398 r 256 [(.x10,0x1b0000)]
 else if r.val=1 then cut 0x334c r 256 [(.x10,0x1b0000)]
 else if guarded r then cut 0x3378 r 256 [(.x13,w (groupCount r))]
 else cut 0x33a4 r 256
private theorem chooses :∀r:Fin 12,cert (branchPath r) (rowIn r) (branched r)=true:=by decide +kernel
theorem branch (r:Fin 12) (s:MachineState) (pr:Match s (rowIn r)):
 ∃t k,k≤8 ∧ Steps signImage s k k t ∧ Match t (branched r) ∧ ∀q,t.getMem q=s.getMem q:=by
 obtain ⟨t,A,m,e⟩:=cert_valid _ _ _ s pr (chooses r)
 have cf:∀r:Fin 12,time (branchPath r) (·.cost.1)=time (branchPath r) (·.cost.2) ∧ time (branchPath r) (·.cost.1)≤8:=by decide +kernel
 rw [←(cf r).1] at A;exact ⟨t,_,(cf r).2,A,m,e⟩

def bank (r i:Nat) : Word:=w (0x680000+6144*(r%2)+24*i)
def owners (b:Bool) (r:Fin 12):Nat:=if r.val=0 then 2^(3+b.toNat) else if r.val=1 then 16*2^(3+b.toNat) else 256
def ownerRegs (r:Fin 12) (b:Bool) (i:Nat):Facts:=
 [(.x8,w r.val),(.x9,w i),(.x18,w (rowDepth r)),(.x23,bank r.val i),(.x22,w (owners b r-i))]++rowConst r
def ownerIn (r:Fin 12) (b:Bool) (i:Nat):Scalar:=⟨0x33c8,ownerRegs r b i⟩
private theorem setup :∀b:Bool,∀r:Fin 12,cert [u33a4] (cut 0x33a4 r (owners b r)) (ownerIn r b 0)=true:=by decide +kernel
theorem start_owners (r:Fin 12) (b:Bool) (s:MachineState) (pr:Match s (cut 0x33a4 r (owners b r))):
 ∃t,Steps signImage s 9 12 t ∧ Match t (ownerIn r b 0) ∧ ∀q,t.getMem q=s.getMem q:=
 cert_valid _ _ _ s pr (setup b r)
theorem begin_rows (s:MachineState) (pc:s.pc=0x3308#64) (h:Physical.SignerTop.Header s):
 ∃t,Steps signImage s 7 7 t ∧ Match t (rowIn 11) ∧ ∀q,t.getMem q=s.getMem q:=
 let p:Scalar:=⟨0x3308,[ (.x19,0x10a0),(.x20,0x1b00d8),(.x2,0xdffea0)]⟩
 cert_valid [u3308] p (rowIn 11) s ⟨pc,holds_cons h.salt (holds_cons h.fs (holds_cons h.stack (holds_nil _)))⟩ (by decide +kernel)
#print axioms branch
#print axioms start_owners
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_nil holds_cons)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def heightPath (r:Fin 12) : List RunBlock:=if r.val=0 then [u339c,u33a0] else [u3350,u3358,u33a0]
def afterHeight (r:Fin 12) (b:Bool):Scalar:=cut (if r.val=0 then 0x339c else 0x3350) r 256 [(.x10,w (3+b.toNat))]
private theorem heightApp : ∀r:Fin 12,r.val≤1 → ∀b:Bool,cert (heightPath r) (afterHeight r b) (cut 0x33a4 r (owners b r))=true:=by decide +kernel
theorem height_read (r:Fin 12) (b:Bool) (z:r.val≤1) (s:MachineState) (pr:Match s (branched r))
 (hv:s.getWord32 0x1b0000#64=.ofNat 32 (3+b.toNat)):
 ∃t,Steps signImage s 1 1 t ∧ Match t (afterHeight r b) ∧ ∀q,t.getMem q=s.getMem q:=by
 have common (t:MachineState) (pc:t.pc=(afterHeight r b).pc) (head:t.getReg .x10=w (3+b.toNat))
   (same:RegsPreserved [.x10] s t):Match t (afterHeight r b):=by
   refine ⟨pc,holds_cons head ?_⟩
   intro k a e
   have ck:∀r:Fin 12,r.val≤1 → ∀q:Reg,∀a,(SignerTop.Facts.read ([(.x8,w r.val),(.x22,256)]++rowConst r) q=some a) →
     q≠.x10 ∧ (branched r).facts.read q=some a:=by
     intro u hu q v eq
     have ht:∀u:Fin 12,u.val≤1 → ∀q:Reg,let op:=SignerTop.Facts.read ([(.x8,w u.val),(.x22,256)]++rowConst u) q
       op.isSome=true → q≠.x10 ∧ (branched u).facts.read q=op:=by
       intro u hu q;fin_cases u <;>first|omega|cases q <;>decide +kernel
     have hh:=ht u hu q (by rw [eq];rfl)
     exact ⟨hh.1,hh.2.trans eq⟩
   obtain ⟨ne,old⟩:=ck r z k a e
   exact (same k (by simpa using ne)).trans (pr.regs k a old)
 have rq:=pr.regs .x10 0x1b0000#64 ((show ∀r:Fin 12,r.val≤1 → (branched r).facts.read .x10=some 0x1b0000#64 by decide +kernel) r z)
 have addr:s.getReg .x10+signExtend12 0#12=0x1b0000#64:=by rw [rq];rfl
 have val:(s.getWord32 (s.getReg .x10+signExtend12 0#12)).zeroExtend 64=w (3+b.toNat):=by rw [addr,hv];cases b <;>rfl
 by_cases zero:r.val=0
 · have pc:s.pc=0x3398#64:=by rw [pr.pc];simp [branched,zero,cut]
   let t:=b3398 s
   have rr:RegsPreserved [.x10] s t:=by intro k hk;cases k <;>first|exact False.elim (hk (by decide))|rfl
   exact ⟨t,b3398_steps s pc (by rw [addr];decide),common t (by change s.pc+4=_;rw [pc];simp [afterHeight,zero,cut]) val rr,fun _=>rfl⟩
 · have one:r.val=1:=by omega
   have pc:s.pc=0x334c#64:=by rw [pr.pc];simp [branched,one,cut]
   let t:=b334c s
   have rr:RegsPreserved [.x10] s t:=by intro k hk;cases k <;>first|exact False.elim (hk (by decide))|rfl
   exact ⟨t,b334c_steps s pc (by rw [addr];decide),common t (by change s.pc+4=_;rw [pc];simp [afterHeight,zero,cut]) val rr,fun _=>rfl⟩
theorem height_run (r:Fin 12) (b:Bool) (z:r.val≤1) (s:MachineState) (pr:Match s (branched r))
 (hv:s.getWord32 0x1b0000#64=.ofNat 32 (3+b.toNat)):
 ∃t k,k≤8 ∧ Steps signImage s k k t ∧ Match t (cut 0x33a4 r (owners b r)) ∧ ∀q,t.getMem q=s.getMem q:=by
 obtain ⟨a,A,m,ma⟩:=height_read r b z s pr hv
 obtain ⟨t,B,pt,mt⟩:=cert_valid _ _ _ a m (heightApp r z b)
 have ck:∀r:Fin 12,time (heightPath r) (·.cost.2)=time (heightPath r) (·.cost.1) ∧ 1+time (heightPath r) (·.cost.1)≤8:=by decide +kernel
 rw [(ck r).1] at B;exact ⟨t,_,(ck r).2,A.trans B,pt,fun q=>(mt q).trans (ma q)⟩
#print axioms height_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_nil holds_cons)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def nonvolatile (k:Reg):Bool:=(k==.x2)|| (TreeFrame.slot k).isSome
def Protects (s t:MachineState):Prop:=∀k,nonvolatile k=true → t.getReg k=s.getReg k
theorem protects_of_call {s t:MachineState} (stack:t.getReg .x2=s.getReg .x2)
 (kept:∀r k,TreeFrame.slot r=some k→t.getReg r=s.getReg r):Protects s t:=by
 intro r eq;by_cases sp:r=.x2
 · subst r;exact stack
 · cases h:TreeFrame.slot r with
   |none=>simp [nonvolatile,h,sp] at eq
   |some k=>exact kept r k h
theorem holds_of_entries {s:MachineState} (fs:Facts) (h:∀kv∈fs,s.getReg kv.1=kv.2):Holds s fs:=by
 induction fs with
 |nil=>exact holds_nil _
 |cons kv ls ih=>rcases kv with ⟨r,v⟩;exact holds_cons (h (r,v) (by simp)) (ih (fun k hk=>h k (List.mem_cons_of_mem _ hk)))
theorem holds_get {s:MachineState} {f:Facts} (h:Holds s f) (r:Reg) (v:Word) (e:f.read r=some v):s.getReg r=v:=h r v e
def consistent (f:Facts):Bool:=f.all (fun kv=>f.read kv.1==some kv.2)
theorem entries_of_holds {s:MachineState} {f:Facts} (h:Holds s f) (ok:consistent f=true):
 ∀kv∈f,s.getReg kv.1=kv.2:=fun kv hk=>h _ _ (eq_of_beq (List.all_eq_true.mp ok kv hk))
theorem hold_kept {s t:MachineState} (fs:Facts) (hp:Protects s t) (h:Holds s fs)
 (ok:consistent fs=true) (kept:fs.all (fun kv=>nonvolatile kv.1)=true):Holds t fs:=by
 apply holds_of_entries
 intro kv hk
 exact (hp kv.1 (List.all_eq_true.mp kept kv hk)).trans (entries_of_holds h ok kv hk)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_cons holds_nil)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure GuardArgs (s:MachineState) (p:Nat) (r:Fin 12) : Prop where
 pc:s.pc=0x103c#64
 link:s.getReg .x1=0x3390#64
 stack:s.getReg .x2=0xdffea0#64
 tag:s.getReg .x10=46#64
 row:s.getReg .x11=w r.val
 pos:s.getReg .x12=w p
 count:s.getReg .x13=w (groupCount r)
 dst:s.getReg .x14=0x610000#64
theorem prepare_guard (s:MachineState) (r:Fin 12) (g:guarded r=true) (h:Match s (branched r))
 (pos:Nat) (location:s.getMem 0x1b00d8#64=w pos):
 ∃t,Steps signImage s 6 6 t ∧ GuardArgs t pos r ∧ Holds t (cut 0x33a4 r 256).facts ∧ ∀q,t.getMem q=s.getMem q:=by
 have ck:∀r:Fin 12,guarded r=true →
  (branched r).pc=0x3378#64 ∧ (branched r).facts.read .x20=some 0x1b00d8#64 ∧
  (branched r).facts.read .x2=some 0xdffea0#64 ∧ (branched r).facts.read .x8=some (w r.val) ∧
  (branched r).facts.read .x13=some (w (groupCount r)) ∧ confirms (branched r).facts (cut 0x33a4 r 256).facts=true:=by decide +kernel
 obtain ⟨pc,ptr,sp,row,groups,keep⟩:=ck r g
 let t:=b3378 s
 have addr:=h.regs _ _ ptr
 have run:=b3378_steps s (h.pc.trans pc) (by simp [Result.obligs,b3378Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr];decide)
 have regs:RegsPreserved [.x1,.x10,.x11,.x12,.x14] s t:=SymState.regsPreserved (by decide) s _
 have kept:Holds t (cut 0x33a4 r 256).facts:=by
   have old:=confirms_sound _ _ h.regs keep
   apply holds_of_entries;intro kv hk
   have ct:∀r:Fin 12,consistent (cut 0x33a4 r 256).facts=true ∧
     (cut 0x33a4 r 256).facts.all (fun q=>decide (q.1∉[Reg.x1,.x10,.x11,.x12,.x14]))=true:=by decide +kernel
   exact (regs kv.1 (of_decide_eq_true (List.all_eq_true.mp (ct r).2 kv hk))).trans (entries_of_holds old (ct r).1 kv hk)
 have posreg:t.getReg .x12=w pos:=by change s.getMem (s.getReg .x20)=_;rw [addr,location]
 exact ⟨t,run,⟨rfl,rfl,h.regs _ _ sp,rfl,h.regs _ _ row,posreg,h.regs _ _ groups,rfl⟩,kept,fun _=>rfl⟩
theorem after_guard (s:MachineState) (r:Fin 12) (p:s.pc=0x3390#64) (h:Holds s (cut 0x33a4 r 256).facts):
 ∃t,Steps signImage s 1 1 t ∧ Match t (cut 0x33a4 r 256) ∧ ∀q,t.getMem q=s.getMem q:=
 ⟨b3390 s,b3390_steps s p (by trivial),⟨rfl,fun k v ek=>((show RegsPreserved [] s (b3390 s) from SymState.regsPreserved (by decide) s _) k (by simp)).trans (h k v ek)⟩,fun _=>rfl⟩
#print axioms prepare_guard
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false

abbrev setupSteps (r:Fin 12) := (if guarded r.val then 30000000 else 0)+40
abbrev setupCycles (r:Fin 12) := (if guarded r.val then 42000000 else 0)+40
def GuardReady (t:MachineState)(d:Decoded)(r:Fin 12)(v:Array Nat):Prop:=
  ∀o,nOwners d r>o→∀j,j<2^rowDepth r→guarded r=true→
  let i:=TreeInputs.guardId r o j
  TreeInputs.guardAt t (TreeInputs.guardAddr i) (TreeInputs.get v i) ∧ TreeInputs.get v i<2^113*36079

structure Prepared (s t:MachineState)(d:Decoded)(r:Fin 12)(v:Array Nat)(c:ExecCost):Prop where
 entry:Match t (ownerIn r d.route 0)
 frame:MemEqOutside guardRanges s t
 guard:GuardReady t d r v
 calls:c.calls=privateFee r.val
 blocks:c.blocks=privateFee r.val
 order:c.steps≤c.cycles
 cycles:c.cycles≤setupCycles r
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignerTop
open F5_2871.Machine.Rv F5_2871.Machine.Base
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem memoryWord32 {s t:MachineState}(m:∀q,t.getMem q=s.getMem q)(p:Word):t.getWord32 p=s.getWord32 p:=by
  unfold MachineState.getWord32;rw[m]

private theorem ordinary (sk:SecretKey)(d:Decoded)(r:Fin 12)(s:MachineState)(no:guarded r=false)
 (pr:Match s (rowIn r))(fs:DecodedState s d):
 SimRun signImage s (guardTape askM sk d r) (setupSteps r) (fun t v c=>Prepared s t d r v c):=by
 obtain ⟨a,n,cap,A,branch',ma⟩:=branch r s pr
 have mid:∃t k,k≤8 ∧ Steps signImage a k k t ∧ Match t (cut 0x33a4 r (owners d.route r)) ∧ ∀q,t.getMem q=a.getMem q:=by
   by_cases small:r.val≤1
   · exact height_run r d.route small a branch' ((memoryWord32 ma _).trans fs.height)
   · have eq:∀(b:Bool)(r:Fin 12),guarded r=false→1<r.val→branched r=cut 0x33a4 r (owners b r):=by
       intro b i notGuard many
       simp only [branched,owners,if_neg (show i.val≠0 by omega),if_neg (show i.val≠1 by omega),notGuard,Bool.false_eq_true,if_false]
     exact ⟨a,0,by decide,.refl _,(eq d.route r no (by omega)) ▸ branch',fun _=>rfl⟩
 obtain ⟨b,k,bound,B,next,mb⟩:=mid
 obtain ⟨t,C,done',mt⟩:=start_owners r d.route b next
 simp only [guardTape,no,Bool.not_false,if_true]
 apply (SimRun.of_steps_val (#[]:Array Nat) ((A.trans B).trans C)).conseq (by simp only [setupSteps,no,if_false];omega)
 rintro u v c ⟨rfl,rfl,rfl⟩ _
 exact ⟨done',fun a _=>(mt a).trans ((mb a).trans (ma a)),fun _ _ _ _ g=>False.elim (by rw [no] at g;contradiction),
    by simp [privateFee,no],by simp [privateFee,no],by change n+k+9≤n+k+12;omega,
    by change n+k+12≤setupCycles r;simp [setupCycles,no];omega⟩

private theorem ready {t u:MachineState}{d:Decoded}{r:Fin 12}{guards:Array Nat}{c:ExecCost}
 (h:GuardOutput r t u guards c){w':MachineState}(mem:∀q,w'.getMem q=u.getMem q):GuardReady w' d r guards:=by
 intro o ho j hj guardedR
 have check:∀(b:Bool)(r:Fin 12),guarded r=true→ owners b r*2^rowDepth r≤512*groupCount r:=by decide +kernel
 have bound:nOwners d r*2^rowDepth r≤512*groupCount r:=check d.route r guardedR
 have less:=Nat.mul_le_mul_right (2^rowDepth r) (Nat.succ_le_of_lt ho)
 rw [Nat.succ_mul] at less
 have index:TreeInputs.guardId r o j<512*groupCount r:=by unfold TreeInputs.guardId;omega
 obtain ⟨a,b,c⟩:=h.value _ index
 exact ⟨⟨(mem _).trans a,(mem _).trans b,(mem _).trans c⟩,h.bound _ index⟩

private theorem guarded_run (guard:GuardCall)(sk:SecretKey)(d:Decoded)(r:Fin 12)(s:MachineState)(yes:guarded r=true)
 (pr:Match s (rowIn r))(fs:DecodedState s d)(rom:Signer.rodata s)(key:KeyAt s sk):
 SimRun signImage s (guardTape askM sk d r) (setupSteps r) (fun t v c=>Prepared s t d r v c):=by
 obtain ⟨a,n,nle,A,branch',ma⟩:=branch r s pr
 obtain ⟨b,B,args,hold,mb⟩:=prepare_guard a r yes branch' _ ((ma _).trans fs.position)
 have memory(q:Word):b.getMem q=s.getMem q:=(mb q).trans (ma q)
 have ro:Signer.rodata b:=fun q l h=>(memory q).trans (rom q l h)
 have kb:KeyAt b sk:=⟨(memory _).trans key.1,(memory _).trans key.2⟩
 have call:=guard d r yes sk b args.pc args.link args.stack args.tag args.row args.pos args.count args.dst kb (Signer.Parameters.loaded ro)
 have pre:=SimRun.steps_then (A.trans B) call
 apply (pre.then_steps_var (M:=10) (Q:=fun t v c=>Prepared s t d r v c) ?_).conseq
     (by simp only [setupSteps,yes,if_true];omega) (fun _ _ _ out _=>out)
 rintro u guards bill ⟨c,h,_,rfl⟩ _
 have nonvol:=protects_of_call (h.stack.trans args.stack.symm) h.kept
 have check:∀r:Fin 12,consistent (cut 0x33a4 r 256).facts=true ∧
   (cut 0x33a4 r 256).facts.all (fun kv=>nonvolatile kv.1)=true:=by decide +kernel
 obtain ⟨v,C,next,mv⟩:=after_guard u r h.pc (hold_kept _ nonvol hold (check r).1 (check r).2)
 have counts:∀(r:Fin 12),guarded r=true→∀b:Bool,owners b r=256:=by decide +kernel
 obtain ⟨t,D,finished,mt⟩:=start_owners r d.route v (by rw [counts r yes];exact next)
 have afterMem(q:Word):t.getMem q=u.getMem q:=(mt q).trans (mv q)
 refine ⟨10,13,t,le_rfl,C.trans D,finished,fun q sep=>(afterMem q).trans ((h.frame q sep).trans (memory q)),
   ready h afterMem,?_,?_,?_,?_⟩
 · change 0+c.calls+0=privateFee r.val;rw [h.calls];simp [privateFee,yes,groupCount,Nat.mul_comm]
 · change 0+c.blocks+0=privateFee r.val;rw [h.blocks];simp [privateFee,yes,groupCount,Nat.mul_comm]
 · change n+6+c.steps+10≤n+6+c.cycles+13;have:=h.order;omega
 · change n+6+c.cycles+13≤setupCycles r;have:=h.cycles;simp [setupCycles,yes];omega

theorem prepare (guard:GuardCall)(sk:SecretKey)(d:Decoded)(r:Fin 12)(s:MachineState)
    (pr:Match s (rowIn r))(fs:DecodedState s d)(rom:Signer.rodata s)(key:KeyAt s sk):
 SimRun signImage s (guardTape askM sk d r) (setupSteps r) (fun t v c=>Prepared s t d r v c):=by
 cases yes:guarded r with
 | false=>exact ordinary sk d r s yes pr fs
 | true=>exact guarded_run guard sk d r s yes pr fs rom key
#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
abbrev w (x : Nat) : Word := .ofNat 64 x
abbrev dest (n : Fin 5) : Word := if n.val=0 then 0xdfff58#64 else TreeFrame.entrySp n+128#64
abbrev returnPC (n : Fin 5) : Word := if n.val=0 then 0x33e4#64 else 0x38dc#64
abbrev writes (n : Fin 5) : List (Nat×Nat) := [(0xdffea0-5*432,(TreeFrame.entrySp n).toNat),
  ((dest n).toNat,(dest n).toNat+24),(0x190000,0x190498)]
def Captures (s t : MachineState) (saved : Saved) : Prop :=
  ∀i : Fin 49,let p:=Inner.openAddr i.val
    match saved.find? (fun g=>g.1=i.val) with
    | some g=>Inner.NodeMem t p g.2
    | none=>∀k : Fin 3,t.getMem (p+w (8*k.val))=s.getMem (p+w (8*k.val))
structure Output (n : Fin 5) (d : Decoded) (r : Fin 12) (owner height idx : Nat) (s t : MachineState)
    (out : Nat×Saved) (c : ExecCost) : Prop where
  pc : t.pc=returnPC n
  sp : t.getReg .x2=TreeFrame.entrySp n
  preserved : ∀j k,TreeFrame.slot j=some k → t.getReg j=s.getReg j
  node : Inner.NodeMem t (dest n) out.1
  captures : Captures s t out.2
  bounded : out.1<2^113*36079 ∧ ∀p∈out.2,p.2<2^113*36079
  slotCounts : ∀slot,slotCount slot out.2=(if owner=ownerAt d r ∧ idx=d.leaves r >>> height then activeSlots (offset r) (rowDepth r) (guarded r) height slot else 0)
  frame : MemEqOutside (writes n) s t
  cycles : c.cycles≤500000
  calls : c.calls=treeFee d.route r height
  blocks : c.blocks=treeFee d.route r height
  steps : c.steps≤c.cycles
def TopCall : Prop := ∀(raw : BitVec 256)(d : Decoded),decode raw=some d → ∀(r : Fin 12)(owner : Nat),
  owner<nOwners d r → ∀ (next guards : Array Nat)(s : MachineState),TreeInputs.Input s d r next guards →
  s.pc=0x3708#64 → s.getReg .x2=0xdffea0#64 → s.getReg .x1=0x33e4#64 → s.getReg .x10=0xdfff58#64 →
  s.getReg .x11=w r.val → s.getReg .x12=w owner → s.getReg .x13=w (rowDepth r) → s.getReg .x14=0#64 →
  SimRun signImage s (treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r owner next guards (rowDepth r) 0)
    200000 (fun t out c=>Output 0 d r owner (rowDepth r) 0 s t out c)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
abbrev rowRanges:List (Nat×Nat):=[(0x160000,0x162040),(0x190000,0x190498),(0x610000,0x628000),(0x680000,0x683000),(0xdffea0-5*432,0xdfff98)]
abbrev actualRows := (List.finRange 12).reverse
def totalCalls (r:Bool):Nat:=(actualRows.map (layerFee r)).sum
abbrev rowsProgram (sk:SecretKey)(d:Decoded) := actualRows.foldlM (signRow SignerTop.askM sk d) (#[],[])
structure RowsOutput (s t:MachineState) (d:Decoded) (v:Array Nat×Saved) (c:ExecCost):Prop where
 pc:t.pc=0x3410#64
 header:SignerTop.Header t
 decoded:DecodedState t d
 rows:∀i,i<2^(3+d.route.toNat)→SignerTop.NodeMem t (SignerTop.bank i) false (SignerTop.valAt v.1 i)
 saved:SignerTop.SavedAt t 49 v.2
 rowsBound:BoundArray v.1 cLimit
 savedBound:∀i,i<49→SignerTop.savedValue v.2 i<cLimit
 frame:MemEqOutside rowRanges s t
 calls:c.calls=totalCalls d.route
 blocks:c.blocks=totalCalls d.route
 cycles:c.cycles≤1600000000
 order:c.steps≤c.cycles
def RowsCall:Prop:=∀(sk:SecretKey)(raw:BitVec 256)(d:Decoded),decode raw=some d → ∀s:MachineState,
 s.pc=0x3308#64 → SignerTop.Header s → DecodedState s d → Signer.rodata s → KeyAt s sk →
 SimRun signImage s (rowsProgram sk d) 700000000 (fun t v c=>RowsOutput s t d v c)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def SavedIf (s:MachineState) (xs:Saved):Prop:=∀i:Fin 49,∀p,(xs.find? (fun v=>v.1=i.val))=some p → Inner.NodeMem s (Inner.openAddr i.val) p.2
def CaptBound (xs:Saved):Prop:=∀p∈xs,p.2<cLimit
theorem saved_if_nil (s:MachineState):SavedIf s []:=by intro i p h;contradiction
theorem saved_if_advance {s t:MachineState} {xs ys:Saved} (old:SavedIf s xs) (cap:TreeCall.Captures s t ys):SavedIf t (ys++xs):=by
 intro i p eq
 have c:=cap i
 rw [List.find?_append] at eq
 cases h:ys.find? (fun v=>v.1=i.val) with
 |some q=>simp only [h,Option.some_or] at eq;simp only [h] at c;cases eq;exact c
 |none=>
   simp only [h,Option.none_or] at eq
   simp only [h] at c
   have n:=old i p eq
   have z:=c 0
   rw [show Inner.openAddr i.val+TreeCall.w (8*(0:Fin 3).val)=Inner.openAddr i.val from BitVec.add_zero _] at z
   exact ⟨z.trans n.1,(c 1).trans n.2.1,(c 2).trans n.2.2⟩
theorem saved_if_keep {s t:MachineState} {xs:Saved} (old:SavedIf s xs)
 (mem:∀(i:Fin 49)(k:Fin 3),t.getMem (Inner.openAddr i.val+w (8*k.val))=s.getMem (Inner.openAddr i.val+w (8*k.val))):SavedIf t xs:=by
 intro i p eq
 have n:=old i p eq
 have z:=mem i 0
 rw [show Inner.openAddr i.val+w (8*(0:Fin 3).val)=Inner.openAddr i.val from BitVec.add_zero _] at z
 exact ⟨z.trans n.1,(mem i 1).trans n.2.1,(mem i 2).trans n.2.2⟩
theorem saved_present {i:Nat} {xs:Saved} (h:0<slotCount i xs):∃p,xs.find? (fun v=>v.1=i)=some p:=by
 induction xs with
 |nil=>simp at h
 |cons p tail ih=>
  by_cases e:p.1=i
  · exact ⟨p,by simp [e]⟩
  · obtain ⟨q,hq⟩:=ih (by simpa [slotCount,e] using h)
    exact ⟨q,by simpa [e] using hq⟩
theorem saved_actual {s:MachineState} {xs:Saved} (h:SavedIf s xs) (covered:∀q:Fin 49,0<slotCount q.val xs):
 SignerTop.SavedAt s 49 xs:=by
 intro i hi
 let j:Fin 49:=⟨i,hi⟩
 obtain ⟨p,hp⟩:=saved_present (covered j)
 have n:=h j p hp
 change xs.find? (fun v=>v.1=i)=some p at hp
 have e:SignerTop.savedValue xs i=p.2:=by simp [SignerTop.savedValue,hp]
 rw [e]
 change Signer.forestOpenedAt s i p.2
 have hi50:i<50:=by omega
 simp only [Signer.forestOpenedAt,if_pos hi50,Signer.wordAt]
 change s.getMem (Inner.openAddr i)=_ ∧ _ ∧ _
 have addr (k:Nat):Inner.openAddr i+w k=w (0x190000+24*i+k):=(BitVec.ofNat_add ..).symm
 exact ⟨n.1,(congrArg s.getMem (addr 8).symm).trans n.2.1,(congrArg s.getMem (addr 16).symm).trans n.2.2⟩
theorem bounded_read (xs:Saved) (bound:CaptBound xs) (i:Nat):SignerTop.savedValue xs i<cLimit:=by
 unfold SignerTop.savedValue
 cases h:xs.find? (fun p=>decide (p.1=i)) with
 |none=>decide
 |some p=>exact bound p (List.mem_of_find?_eq_some h)
theorem bound_append (a b:Saved) (ha:CaptBound a) (hb:CaptBound b):CaptBound (a++b):=by
 intro p hp;exact (List.mem_append.mp hp).elim (ha p) (hb p)
theorem count_after_tree {s t:MachineState}{d:Decoded}{r:Fin 12}{o:Nat}{out:Nat×Saved}{c:ExecCost}
 (h:TreeCall.Output 0 d r o (rowDepth r) 0 s t out c) (leaf:d.leaves r<2^rowDepth r) (slot:Nat):
 slotCount slot out.2= (if o=ownerAt d r then rowTick r slot else 0):=by
 have zero:d.leaves r >>> rowDepth r=0:=by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt leaf
 rw [h.slotCounts,zero,activeSlots_full]
 simp only [and_true,rowTick]
#print axioms saved_actual
#print axioms count_after_tree
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_nil holds_cons)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure TreeArgs (s:MachineState) (r:Fin 12) (i:Nat):Prop where
 pc:s.pc=0x3708#64
 stack:s.getReg .x2=0xdffea0#64
 ret:s.getReg .x1=0x33e4#64
 dst:s.getReg .x10=0xdfff58#64
 row:s.getReg .x11=w r.val
 owner:s.getReg .x12=w i
 height:s.getReg .x13=w (rowDepth r)
 idx:s.getReg .x14=0#64
theorem owner_hold_kept (s t:MachineState) (r:Fin 12) (b:Bool) (i:Nat)
 (keep:Protects s t) (h:Holds s (ownerRegs r b i)):Holds t (ownerRegs r b i):=by
 intro k v eq
 cases k <;>first|exact (keep _ rfl).trans (h _ _ eq)|contradiction
theorem prepare_tree (s:MachineState) (r:Fin 12) (b:Bool) (i:Nat) (pr:Match s (ownerIn r b i)):
 ∃t,Steps signImage s 7 7 t ∧ TreeArgs t r i ∧ Holds t (ownerRegs r b i) ∧ ∀q,t.getMem q=s.getMem q:=by
 let t:=b33c8 s
 have sp:s.getReg .x2=0xdffea0#64:=pr.regs _ _ rfl
 have dest:t.getReg .x10=0xdfff58#64:=by change s.getReg .x2+_= _;rw [sp];rfl
 have copy:RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14] s t:=SymState.regsPreserved (by decide) s _
 have hold:Holds t (ownerRegs r b i):=by
   intro k v eq
   cases k <;>first|exact (copy _ (by decide)).trans (pr.regs _ _ eq)|contradiction
 exact ⟨t,b33c8_steps s pr.pc (by trivial),⟨rfl,sp,rfl,dest,(pr.regs .x8 _ rfl),(pr.regs .x9 _ rfl),(pr.regs .x18 _ rfl),rfl⟩,hold,fun _=>rfl⟩
def atEnd (r:Fin 12):Scalar:=⟨0x3324,(.x8,w r.val)::rowConst r⟩
def nextRow (r:Fin 12):Scalar:=if h:r.val=0 then ⟨0x3410,constants⟩ else rowIn ⟨r.val-1,by omega⟩
theorem advance_row (s:MachineState) (r:Fin 12) (pr:Match s (atEnd r)):
 ∃t,Steps signImage s 3 3 t ∧ Match t (nextRow r) ∧ ∀q,t.getMem q=s.getMem q:=
 cert_valid [u3324] (atEnd r) (nextRow r) s pr ((show ∀r:Fin 12,cert [u3324] (atEnd r) (nextRow r)=true by decide +kernel) r)
#print axioms prepare_tree
#print axioms advance_row
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end
