import ShrincsGolfCandidate.Caps2833.Signer.Stage.LowerQuery
import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def location (j : Nat) (k : Fin 4) := slot j+BitVec.ofNat 64 (8*k.val)
def region (j n : Nat) (x : Word) := ∃ i,i<n ∧ ∃ k : Fin 4,x=location (j+i) k
def stored (s : MachineState) (j : Nat) : List (BitVec 256) → Prop
 | [] => True
 | a::xs => (∀k:Fin 4,s.getMem (location j k)=a.extractLsb' (64*k.val) 64) ∧ stored s (j+1) xs

private theorem nextRegion (j n : Nat) (x : Word) :
    region j (n+1) x ↔ (∃ k : Fin 4,x=location j k) ∨ region (j+1) n x := by
  constructor
  · rintro ⟨i,hi,k,h⟩;cases i with
    | zero=>exact .inl ⟨k,by simpa using h⟩
    | succ i=>exact .inr ⟨i,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩
  · rintro (⟨k,h⟩|⟨i,hi,k,h⟩)
    · exact ⟨0,by omega,k,by simpa using h⟩
    · exact ⟨i+1,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩

private theorem disjoint (j n : Nat) (k : Fin 4) (lim : j+n<258) : ¬ region (j+1) n (location j k) := by
  rintro ⟨i,hi,m,eq⟩
  have en:=congrArg BitVec.toNat eq
  have hk:=k.isLt;have hm:=m.isLt
  simp only [location,slot,BitVec.toNat_add,BitVec.toNat_ofNat] at en
  omega

def keep (s t : MachineState) (j n : Nat) := ∀x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
    ¬region j n x→t.getMem x=s.getMem x

structure Done (sk : SecretKey) (l tree i j n : Nat) (s t : MachineState) (xs : List (BitVec 256)) (c : ExecCost) : Prop where
  pc : t.pc=0x1288#64
  ptr : t.getReg .x14=slot (j+n)
  stop : t.getReg .x24=slot (j+n)
  inc : t.getReg .x23=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved temps s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x1288#64 else 0x1240#64)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x24=slot (j+n)) (inc : s.getReg .x23=4096#64) :
    SimRun signImage s (batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n i)
      (18*n) (fun t xs c=>Done sk l tree i j n s t xs c) := by
  induction n generalizing i j s with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,addr,stop,inc,input,trivial,fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | succ n ih=>
    let k : Fin 258:=⟨j,by omega⟩
    have one':=one s (by simpa using pc) sk l tree i k (j+(n+1)) bound input addr stop inc
    let cont (a : BitVec 256) := do
      let xs ← batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n (i+1)
      pure (a::xs)
    have full:=one'.bind (m₂:=18*n) (ideal₂:=cont)
      (P₂:=fun t a _ u ys c=>∃xs,ys=a::xs ∧ Done sk l tree (i+1) (j+1) n t u xs c) (fun t raw z h _=>by
        obtain ⟨_,atPc,pointer,end',inc',inp,_,_,_⟩:=h
        have eq:(j+1=j+(n+1)) ↔ n=0:=by omega
        have next:t.pc=(if n=0 then 0x1288#64 else 0x1240#64) := by simpa only [k,eq] using atPc
        have rest:=ih (i+1) (j+1) t (by omega) next inp pointer (by simpa only [show (j+1+n)=j+(n+1) by omega] using end') inc'
        have mapped:=rest.map (fun xs : List (BitVec 256)=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply full.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨start,_,_,_,_,_,single,preserve,rfl⟩,_,⟨xs,rfl,rest⟩,_,rfl⟩ _
    have jEq:j+1+n=j+(n+1):=by omega
    have iEq:i+1+n=i+(n+1):=by omega
    refine ⟨rest.pc,by simpa only [jEq] using rest.ptr,by simpa only [jEq] using rest.stop,rest.inc,
      by simpa only [iEq] using rest.afterInput,⟨?_,rest.vals⟩,?_,fun q hq=>(rest.regs q hq).trans (start ▸ afterRegs s raw q hq),by simp [rest.length],?_⟩
    · intro m
      have g:=valid_slots k m
      have ds : location j m≠src := g.2 4
      exact (rest.frame _ ds (fun a=>g.2 ⟨a.val,by omega⟩) (disjoint j n m (by omega))).trans (single m)
    · intro x hs hd no
      have both := not_or.mp (fun h=>no ((nextRegion j n x).2 h))
      exact (rest.frame x hs hd both.2).trans (preserve x hs hd (fun k he=>both.1 ⟨k,he⟩))
    · rw [rest.cost]
      simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms hash_loop
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffd90#64
abbrev src : Word := sp+56
abbrev dst : Word := sp+24

structure Input (s : MachineState) (sk : SecretKey) (l tree i : Nat) : Prop where
  ptr : s.getReg .x2=sp
  addr : s.getMem src=BitVec.ofNat 64 (45+256*l+4096*i)
  treeId : s.getMem (src+8)=BitVec.ofNat 64 tree
  key0 : s.getMem (src+16)=sk.extractLsb' 0 64
  key1 : s.getMem (src+24)=sk.extractLsb' 64 64
  z0 : s.getMem (src+32)=0
  z1 : s.getMem (src+40)=0
  z2 : s.getMem (src+48)=0
  z3 : s.getMem (src+56)=0

/-- The signer repeats exactly this direct packet request for every 32-byte block of every full group. -/
theorem query (s : MachineState) (pc : s.pc=0x144c#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b144c s) ans ∧ t.pc=0x1460 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b144c s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+56=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+24=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b144c_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b145c_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev slot (j : Nat) : Word := .ofNat 64 (0x160000+32*j)

theorem valid_slots (j : Fin 258) :
    ∀ k : Fin 4, accessValid (slot j+BitVec.ofNat 64 (8*k.val)) 8=true ∧
      (∀ m : Fin 5, slot j+BitVec.ofNat 64 (8*k.val) ≠ dst+BitVec.ofNat 64 (8*m.val)) := by
  intro k
  have jh:=j.isLt;have kh:=k.isLt
  have val : (slot j+BitVec.ofNat 64 (8*k.val)).toNat = 0x160000+32*j.val+8*k.val := by
    simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  constructor
  · simp [accessValid,rangeValid,val,MEMORY_BYTES];omega
  · intro m eq
    have nat:=congrArg BitVec.toNat eq
    rw [val] at nat
    have mval : (dst+BitVec.ofNat 64 (8*m.val)).toNat=0xdffda8+8*m.val := by fin_cases m <;> decide
    rw [mval] at nat
    have mh:=m.isLt
    omega

theorem step12 (s : MachineState) (p : s.pc=0x1460) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x13=slot j) : Steps signImage s 12 12 (b1460 s) := by
  apply b1460_steps s p
  simp only [Result.obligs,b1460Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x13=slot j) :
    (∀ k : Fin 4,(b1460 s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b1460 s).getMem src=s.getMem src+s.getReg .x14 ∧
    (b1460 s).getReg .x13=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b1460 s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+56#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+56#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+56#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+56#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b1460,b1460Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b1460,b1460Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x13+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b1460,b1460Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState)(sk:SecretKey)(tree:Nat)(pc:s.pc=0x140c#64)(ss:s.getReg .x2=TopTail296.sp)
  (tr:s.getReg .x19=BitVec.ofNat 64 tree)(lo:s.getMem 0#64=sk.extractLsb' 0 64)(hi:s.getMem 8#64=sk.extractLsb' 64 64) :
  let t:=b143c (b140c s)
  Steps signImage s 16 16 t ∧ t.pc=0x144c#64 ∧ TopTail296.Input t sk 3 tree (3120) ∧
   t.getReg .x13=TopTail296.slot 0 ∧ t.getReg .x15=TopTail296.slot 150 ∧ t.getReg .x14=4096#64 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
   (∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x) :=by
  let u:=b140c s
  let t:=b143c u
  have spU:u.getReg .x2=TopTail296.sp:=ss
  have U:Steps signImage s _ _ u:=b140c_steps s pc (by simp [Result.obligs,b140cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,TopTail296.sp] <;> decide)
  have T:Steps signImage u _ _ t:=b143c_steps u rfl (by simp [Result.obligs,b143cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,TopTail296.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat) : t.getMem x=s.getMem x:=by
    have d0 (v:MachineState) (stk:v.getReg .x2=TopTail296.sp) : (b140c v).getMem x=v.getMem x:=by
      change memEval v b140cSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b140cSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    have d1 (v:MachineState) (stk:v.getReg .x2=TopTail296.sp) : (b143c v).getMem x=v.getMem x:=by
      change memEval v b143cSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b143cSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
    exact (d1 u spU).trans (d0 s ss)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b143cSym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b140cSym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,rfl,⟨ss,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,R,frame⟩
  all_goals simp (config:={decide:=true}) only [t,u,b140c,b143c,Result.toState_getReg,Result.toState_getMem,
    b140cSym.res,b143cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,TopTail296.sp,TopTail296.src,TopTail296.slot,lo,hi,tr,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals rfl
#print axioms form
end ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopTail296
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b1490 (b1460 (writeHash (b144c s) a))

abbrev temps : List Reg := [.x5,.x10,.x11,.x12,.x13]

theorem afterRegs (s:MachineState)(a:BitVec 256):RegsPreserved temps s (after s a):=by
  intro j hj;cases j <;> first | exact False.elim (hj (by decide)) | rfl

theorem slot_ne (j : Fin 258) (k : Fin 4) (m : Fin 8) :
    src+BitVec.ofNat 64 (8*m.val)≠slot j+BitVec.ofNat 64 (8*k.val) := by
  intro eq
  have v:=congrArg BitVec.toNat eq
  have hi:=j.isLt
  have hk:=k.isLt
  have x : (src+BitVec.ofNat 64 (8*m.val)).toNat=0xdffdc8+8*m.val := by fin_cases m <;> decide
  rw [x] at v
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat] at v
  omega

theorem slot_inj (a b : Nat) (ha : a≤258) (hb : b≤258) : slot a=slot b ↔ a=b := by
  constructor
  · intro h
    have e:=congrArg BitVec.toNat h
    simp only [slot,BitVec.toNat_ofNat] at e;omega
  · rintro rfl;rfl

private theorem tag_advance (l i : Nat) :
    BitVec.ofNat 64 (45+256*l+4096*i)+4096#64=BitVec.ofNat 64 (45+256*l+4096*(i+1)) := by
  rw [show 4096#64=BitVec.ofNat 64 4096 from rfl,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

private theorem next_pc (t : MachineState) (a b : Nat) (ha : a≤258) (hb : b≤258)
    (pa : t.getReg .x13=slot a) (pb : t.getReg .x15=slot b) :
    (b1490 t).pc=(if a=b then 0x1494#64 else 0x144c#64) := by
  change (if t.getReg .x13 != t.getReg .x15 then 0x144c#64 else 0x1494#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x144c#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x13=slot j)
    (stop : s.getReg .x15=slot endIdx) (inc : s.getReg .x14=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x1494#64 else 0x144c#64) ∧
      t.getReg .x13=slot (j.val+1) ∧ t.getReg .x15=slot endIdx ∧ t.getReg .x14=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b144c s) raw
  let v:=b1460 u
  have ua : u.getReg .x13=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b1490_steps v (by rfl) (by trivial)
  have st : v.getReg .x15=slot endIdx:=stop
  have add : u.getReg .x14=4096#64:=inc
  have keepSrc (m : Fin 8) : u.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply keep <;> fin_cases m <;> decide
  have unchanged (m : Fin 8) (nz : m.val≠0) :
      v.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply Eq.trans _ (keepSrc m)
    apply fr
    · revert m;decide
    · exact fun k=>slot_ne j k m
  have h0 : u.getMem src=s.getMem src := by simpa using keepSrc 0
  have tag : v.getMem src=BitVec.ofNat 64 (45+256*l+4096*(i+1)) := by
    rw [header,h0,input.addr,add,tag_advance]
  have pinj:=slot_inj (j.val+1) endIdx (by have :=j.isLt;omega) le
  refine ⟨13,13,after s raw,by decide,copy.trans branch,rfl,?_,pointer,stop,inc,?_,?_,?_,rfl⟩
  · exact next_pc v _ _ (by have :=j.isLt;omega) le pointer st
  · refine ⟨input.ptr,tag,(unchanged 1 (by decide)).trans input.treeId,(unchanged 2 (by decide)).trans input.key0,
      (unchanged 3 (by decide)).trans input.key1,(unchanged 4 (by decide)).trans input.z0,
      (unchanged 5 (by decide)).trans input.z1,(unchanged 6 (by decide)).trans input.z2,(unchanged 7 (by decide)).trans input.z3⟩
  · intro k
    apply (mem k).trans
    fin_cases k <;> first | simpa using q0 | exact q1 | exact q2 | exact q3
  · intro x hs hd hk
    have h:=fr x hs hk
    have d0:=hd 0
    exact h.trans (keep x (by simpa using d0) (hd 1) (hd 2) (hd 3))

#print axioms one
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def location (j : Nat) (k : Fin 4) := slot j+BitVec.ofNat 64 (8*k.val)
def region (j n : Nat) (x : Word) := ∃ i,i<n ∧ ∃ k : Fin 4,x=location (j+i) k
def stored (s : MachineState) (j : Nat) : List (BitVec 256) → Prop
 | [] => True
 | a::xs => (∀k:Fin 4,s.getMem (location j k)=a.extractLsb' (64*k.val) 64) ∧ stored s (j+1) xs

private theorem nextRegion (j n : Nat) (x : Word) :
    region j (n+1) x ↔ (∃ k : Fin 4,x=location j k) ∨ region (j+1) n x := by
  constructor
  · rintro ⟨i,hi,k,h⟩;cases i with
    | zero=>exact .inl ⟨k,by simpa using h⟩
    | succ i=>exact .inr ⟨i,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩
  · rintro (⟨k,h⟩|⟨i,hi,k,h⟩)
    · exact ⟨0,by omega,k,by simpa using h⟩
    · exact ⟨i+1,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩

private theorem disjoint (j n : Nat) (k : Fin 4) (lim : j+n<258) : ¬ region (j+1) n (location j k) := by
  rintro ⟨i,hi,m,eq⟩
  have en:=congrArg BitVec.toNat eq
  have hk:=k.isLt;have hm:=m.isLt
  simp only [location,slot,BitVec.toNat_add,BitVec.toNat_ofNat] at en
  omega

def keep (s t : MachineState) (j n : Nat) := ∀x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
    ¬region j n x→t.getMem x=s.getMem x

structure Done (sk : SecretKey) (l tree i j n : Nat) (s t : MachineState) (xs : List (BitVec 256)) (c : ExecCost) : Prop where
  pc : t.pc=0x1494#64
  ptr : t.getReg .x13=slot (j+n)
  stop : t.getReg .x15=slot (j+n)
  inc : t.getReg .x14=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved temps s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x1494#64 else 0x144c#64)
    (input : Input s sk l tree i) (addr : s.getReg .x13=slot j)
    (stop : s.getReg .x15=slot (j+n)) (inc : s.getReg .x14=4096#64) :
    SimRun signImage s (batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n i)
      (18*n) (fun t xs c=>Done sk l tree i j n s t xs c) := by
  induction n generalizing i j s with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,addr,stop,inc,input,trivial,fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | succ n ih=>
    let k : Fin 258:=⟨j,by omega⟩
    have one':=one s (by simpa using pc) sk l tree i k (j+(n+1)) bound input addr stop inc
    let cont (a : BitVec 256) := do
      let xs ← batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n (i+1)
      pure (a::xs)
    have full:=one'.bind (m₂:=18*n) (ideal₂:=cont)
      (P₂:=fun t a _ u ys c=>∃xs,ys=a::xs ∧ Done sk l tree (i+1) (j+1) n t u xs c) (fun t raw z h _=>by
        obtain ⟨_,atPc,pointer,end',inc',inp,_,_,_⟩:=h
        have eq:(j+1=j+(n+1)) ↔ n=0:=by omega
        have next:t.pc=(if n=0 then 0x1494#64 else 0x144c#64) := by simpa only [k,eq] using atPc
        have rest:=ih (i+1) (j+1) t (by omega) next inp pointer (by simpa only [show (j+1+n)=j+(n+1) by omega] using end') inc'
        have mapped:=rest.map (fun xs : List (BitVec 256)=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply full.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨start,_,_,_,_,_,single,preserve,rfl⟩,_,⟨xs,rfl,rest⟩,_,rfl⟩ _
    have jEq:j+1+n=j+(n+1):=by omega
    have iEq:i+1+n=i+(n+1):=by omega
    refine ⟨rest.pc,by simpa only [jEq] using rest.ptr,by simpa only [jEq] using rest.stop,rest.inc,
      by simpa only [iEq] using rest.afterInput,⟨?_,rest.vals⟩,?_,fun q hq=>(rest.regs q hq).trans (start ▸ afterRegs s raw q hq),by simp [rest.length],?_⟩
    · intro m
      have g:=valid_slots k m
      have ds : location j m≠src := g.2 4
      exact (rest.frame _ ds (fun a=>g.2 ⟨a.val,by omega⟩) (disjoint j n m (by omega))).trans (single m)
    · intro x hs hd no
      have both := not_or.mp (fun h=>no ((nextRegion j n x).2 h))
      exact (rest.frame x hs hd both.2).trans (preserve x hs hd (fun k he=>both.1 ⟨k,he⟩))
    · rw [rest.cost]
      simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms hash_loop
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail296
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffd90#64
abbrev src : Word := sp+56
abbrev dst : Word := sp+24

structure Input (s : MachineState) (sk : SecretKey) (l tree i : Nat) : Prop where
  ptr : s.getReg .x2=sp
  addr : s.getMem src=BitVec.ofNat 64 (45+256*l+4096*i)
  treeId : s.getMem (src+8)=BitVec.ofNat 64 tree
  key0 : s.getMem (src+16)=sk.extractLsb' 0 64
  key1 : s.getMem (src+24)=sk.extractLsb' 64 64
  z0 : s.getMem (src+32)=0
  z1 : s.getMem (src+40)=0
  z2 : s.getMem (src+48)=0
  z3 : s.getMem (src+56)=0

/-- The signer repeats exactly this direct packet request for every 32-byte block of every full group. -/
theorem query (s : MachineState) (pc : s.pc=0x12e4#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b12e4 s) ans ∧ t.pc=0x12f8 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b12e4 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+56=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+24=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b12e4_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b12f4_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev slot (j : Nat) : Word := .ofNat 64 (0x160000+32*j)

theorem valid_slots (j : Fin 258) :
    ∀ k : Fin 4, accessValid (slot j+BitVec.ofNat 64 (8*k.val)) 8=true ∧
      (∀ m : Fin 5, slot j+BitVec.ofNat 64 (8*k.val) ≠ dst+BitVec.ofNat 64 (8*m.val)) := by
  intro k
  have jh:=j.isLt;have kh:=k.isLt
  have val : (slot j+BitVec.ofNat 64 (8*k.val)).toNat = 0x160000+32*j.val+8*k.val := by
    simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  constructor
  · simp [accessValid,rangeValid,val,MEMORY_BYTES];omega
  · intro m eq
    have nat:=congrArg BitVec.toNat eq
    rw [val] at nat
    have mval : (dst+BitVec.ofNat 64 (8*m.val)).toNat=0xdffda8+8*m.val := by fin_cases m <;> decide
    rw [mval] at nat
    have mh:=m.isLt
    omega

theorem step12 (s : MachineState) (p : s.pc=0x12f8) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x13=slot j) : Steps signImage s 12 12 (b12f8 s) := by
  apply b12f8_steps s p
  simp only [Result.obligs,b12f8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x13=slot j) :
    (∀ k : Fin 4,(b12f8 s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b12f8 s).getMem src=s.getMem src+s.getReg .x14 ∧
    (b12f8 s).getReg .x13=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b12f8 s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+56#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+56#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+56#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+56#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b12f8,b12f8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b12f8,b12f8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x13+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b12f8,b12f8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState)(sk:SecretKey)(tree:Nat)(pc:s.pc=0x12a8#64)(ss:s.getReg .x2=TopTail44.sp)
  (tr:s.getReg .x19=BitVec.ofNat 64 tree)(lo:s.getMem 0#64=sk.extractLsb' 0 64)(hi:s.getMem 8#64=sk.extractLsb' 64 64) :
  let t:=b12d8 (b12a8 s)
  Steps signImage s 15 15 t ∧ t.pc=0x12e4#64 ∧ TopTail44.Input t sk 3 tree (1290) ∧
   t.getReg .x13=TopTail44.slot 0 ∧ t.getReg .x15=TopTail44.slot 24 ∧ t.getReg .x14=4096#64 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
   (∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x) :=by
  let u:=b12a8 s
  let t:=b12d8 u
  have spU:u.getReg .x2=TopTail44.sp:=ss
  have U:Steps signImage s _ _ u:=b12a8_steps s pc (by simp [Result.obligs,b12a8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,TopTail44.sp] <;> decide)
  have T:Steps signImage u _ _ t:=b12d8_steps u rfl (by simp [Result.obligs,b12d8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,TopTail44.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat) : t.getMem x=s.getMem x:=by
    have d0 (v:MachineState) (stk:v.getReg .x2=TopTail44.sp) : (b12a8 v).getMem x=v.getMem x:=by
      change memEval v b12a8Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b12a8Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    have d1 (v:MachineState) (stk:v.getReg .x2=TopTail44.sp) : (b12d8 v).getMem x=v.getMem x:=by
      change memEval v b12d8Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b12d8Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
    exact (d1 u spU).trans (d0 s ss)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b12d8Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b12a8Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,rfl,⟨ss,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,R,frame⟩
  all_goals simp (config:={decide:=true}) only [t,u,b12a8,b12d8,Result.toState_getReg,Result.toState_getMem,
    b12a8Sym.res,b12d8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,TopTail44.sp,TopTail44.src,TopTail44.slot,lo,hi,tr,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals rfl
#print axioms form
end ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopTail44
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b1328 (b12f8 (writeHash (b12e4 s) a))

abbrev temps : List Reg := [.x5,.x10,.x11,.x12,.x13]

theorem afterRegs (s:MachineState)(a:BitVec 256):RegsPreserved temps s (after s a):=by
  intro j hj;cases j <;> first | exact False.elim (hj (by decide)) | rfl

theorem slot_ne (j : Fin 258) (k : Fin 4) (m : Fin 8) :
    src+BitVec.ofNat 64 (8*m.val)≠slot j+BitVec.ofNat 64 (8*k.val) := by
  intro eq
  have v:=congrArg BitVec.toNat eq
  have hi:=j.isLt
  have hk:=k.isLt
  have x : (src+BitVec.ofNat 64 (8*m.val)).toNat=0xdffdc8+8*m.val := by fin_cases m <;> decide
  rw [x] at v
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat] at v
  omega

theorem slot_inj (a b : Nat) (ha : a≤258) (hb : b≤258) : slot a=slot b ↔ a=b := by
  constructor
  · intro h
    have e:=congrArg BitVec.toNat h
    simp only [slot,BitVec.toNat_ofNat] at e;omega
  · rintro rfl;rfl

private theorem tag_advance (l i : Nat) :
    BitVec.ofNat 64 (45+256*l+4096*i)+4096#64=BitVec.ofNat 64 (45+256*l+4096*(i+1)) := by
  rw [show 4096#64=BitVec.ofNat 64 4096 from rfl,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

private theorem next_pc (t : MachineState) (a b : Nat) (ha : a≤258) (hb : b≤258)
    (pa : t.getReg .x13=slot a) (pb : t.getReg .x15=slot b) :
    (b1328 t).pc=(if a=b then 0x132c#64 else 0x12e4#64) := by
  change (if t.getReg .x13 != t.getReg .x15 then 0x12e4#64 else 0x132c#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x12e4#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x13=slot j)
    (stop : s.getReg .x15=slot endIdx) (inc : s.getReg .x14=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x132c#64 else 0x12e4#64) ∧
      t.getReg .x13=slot (j.val+1) ∧ t.getReg .x15=slot endIdx ∧ t.getReg .x14=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b12e4 s) raw
  let v:=b12f8 u
  have ua : u.getReg .x13=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b1328_steps v (by rfl) (by trivial)
  have st : v.getReg .x15=slot endIdx:=stop
  have add : u.getReg .x14=4096#64:=inc
  have keepSrc (m : Fin 8) : u.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply keep <;> fin_cases m <;> decide
  have unchanged (m : Fin 8) (nz : m.val≠0) :
      v.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply Eq.trans _ (keepSrc m)
    apply fr
    · revert m;decide
    · exact fun k=>slot_ne j k m
  have h0 : u.getMem src=s.getMem src := by simpa using keepSrc 0
  have tag : v.getMem src=BitVec.ofNat 64 (45+256*l+4096*(i+1)) := by
    rw [header,h0,input.addr,add,tag_advance]
  have pinj:=slot_inj (j.val+1) endIdx (by have :=j.isLt;omega) le
  refine ⟨13,13,after s raw,by decide,copy.trans branch,rfl,?_,pointer,stop,inc,?_,?_,?_,rfl⟩
  · exact next_pc v _ _ (by have :=j.isLt;omega) le pointer st
  · refine ⟨input.ptr,tag,(unchanged 1 (by decide)).trans input.treeId,(unchanged 2 (by decide)).trans input.key0,
      (unchanged 3 (by decide)).trans input.key1,(unchanged 4 (by decide)).trans input.z0,
      (unchanged 5 (by decide)).trans input.z1,(unchanged 6 (by decide)).trans input.z2,(unchanged 7 (by decide)).trans input.z3⟩
  · intro k
    apply (mem k).trans
    fin_cases k <;> first | simpa using q0 | exact q1 | exact q2 | exact q3
  · intro x hs hd hk
    have h:=fr x hs hk
    have d0:=hd 0
    exact h.trans (keep x (by simpa using d0) (hd 1) (hd 2) (hd 3))

#print axioms one
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def location (j : Nat) (k : Fin 4) := slot j+BitVec.ofNat 64 (8*k.val)
def region (j n : Nat) (x : Word) := ∃ i,i<n ∧ ∃ k : Fin 4,x=location (j+i) k
def stored (s : MachineState) (j : Nat) : List (BitVec 256) → Prop
 | [] => True
 | a::xs => (∀k:Fin 4,s.getMem (location j k)=a.extractLsb' (64*k.val) 64) ∧ stored s (j+1) xs

private theorem nextRegion (j n : Nat) (x : Word) :
    region j (n+1) x ↔ (∃ k : Fin 4,x=location j k) ∨ region (j+1) n x := by
  constructor
  · rintro ⟨i,hi,k,h⟩;cases i with
    | zero=>exact .inl ⟨k,by simpa using h⟩
    | succ i=>exact .inr ⟨i,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩
  · rintro (⟨k,h⟩|⟨i,hi,k,h⟩)
    · exact ⟨0,by omega,k,by simpa using h⟩
    · exact ⟨i+1,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩

private theorem disjoint (j n : Nat) (k : Fin 4) (lim : j+n<258) : ¬ region (j+1) n (location j k) := by
  rintro ⟨i,hi,m,eq⟩
  have en:=congrArg BitVec.toNat eq
  have hk:=k.isLt;have hm:=m.isLt
  simp only [location,slot,BitVec.toNat_add,BitVec.toNat_ofNat] at en
  omega

def keep (s t : MachineState) (j n : Nat) := ∀x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
    ¬region j n x→t.getMem x=s.getMem x

structure Done (sk : SecretKey) (l tree i j n : Nat) (s t : MachineState) (xs : List (BitVec 256)) (c : ExecCost) : Prop where
  pc : t.pc=0x132c#64
  ptr : t.getReg .x13=slot (j+n)
  stop : t.getReg .x15=slot (j+n)
  inc : t.getReg .x14=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved temps s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x132c#64 else 0x12e4#64)
    (input : Input s sk l tree i) (addr : s.getReg .x13=slot j)
    (stop : s.getReg .x15=slot (j+n)) (inc : s.getReg .x14=4096#64) :
    SimRun signImage s (batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n i)
      (18*n) (fun t xs c=>Done sk l tree i j n s t xs c) := by
  induction n generalizing i j s with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,addr,stop,inc,input,trivial,fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | succ n ih=>
    let k : Fin 258:=⟨j,by omega⟩
    have one':=one s (by simpa using pc) sk l tree i k (j+(n+1)) bound input addr stop inc
    let cont (a : BitVec 256) := do
      let xs ← batch (fun b=>ask (Logical.privateQuery sk 45 l tree b)) n (i+1)
      pure (a::xs)
    have full:=one'.bind (m₂:=18*n) (ideal₂:=cont)
      (P₂:=fun t a _ u ys c=>∃xs,ys=a::xs ∧ Done sk l tree (i+1) (j+1) n t u xs c) (fun t raw z h _=>by
        obtain ⟨_,atPc,pointer,end',inc',inp,_,_,_⟩:=h
        have eq:(j+1=j+(n+1)) ↔ n=0:=by omega
        have next:t.pc=(if n=0 then 0x132c#64 else 0x12e4#64) := by simpa only [k,eq] using atPc
        have rest:=ih (i+1) (j+1) t (by omega) next inp pointer (by simpa only [show (j+1+n)=j+(n+1) by omega] using end') inc'
        have mapped:=rest.map (fun xs : List (BitVec 256)=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply full.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨start,_,_,_,_,_,single,preserve,rfl⟩,_,⟨xs,rfl,rest⟩,_,rfl⟩ _
    have jEq:j+1+n=j+(n+1):=by omega
    have iEq:i+1+n=i+(n+1):=by omega
    refine ⟨rest.pc,by simpa only [jEq] using rest.ptr,by simpa only [jEq] using rest.stop,rest.inc,
      by simpa only [iEq] using rest.afterInput,⟨?_,rest.vals⟩,?_,fun q hq=>(rest.regs q hq).trans (start ▸ afterRegs s raw q hq),by simp [rest.length],?_⟩
    · intro m
      have g:=valid_slots k m
      have ds : location j m≠src := g.2 4
      exact (rest.frame _ ds (fun a=>g.2 ⟨a.val,by omega⟩) (disjoint j n m (by omega))).trans (single m)
    · intro x hs hd no
      have both := not_or.mp (fun h=>no ((nextRegion j n x).2 h))
      exact (rest.frame x hs hd both.2).trans (preserve x hs hd (fun k he=>both.1 ⟨k,he⟩))
    · rw [rest.cost]
      simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms hash_loop
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopTail44
end
