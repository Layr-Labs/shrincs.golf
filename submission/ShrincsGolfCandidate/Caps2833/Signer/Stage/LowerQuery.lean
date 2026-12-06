import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
import ShrincsGolfCandidate.Caps2833.Signer.Ordered

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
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
theorem query (s : MachineState) (pc : s.pc=0x155c#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b155c s) ans ∧ t.pc=0x1570 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b155c s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+56=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+24=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b155c_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b156c_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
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

theorem step12 (s : MachineState) (p : s.pc=0x1570) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x14=slot j) : Steps signImage s 12 12 (b1570 s) := by
  apply b1570_steps s p
  simp only [Result.obligs,b1570Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x14=slot j) :
    (∀ k : Fin 4,(b1570 s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b1570 s).getMem src=s.getMem src+s.getReg .x27 ∧
    (b1570 s).getReg .x14=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b1570 s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+56#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+56#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+56#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+56#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b1570,b1570Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b1570,b1570Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x14+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b1570,b1570Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderLower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState)(sk:SecretKey)(tree:Nat)(pc:s.pc=0x1520#64)(ss:s.getReg .x2=Lower.sp)
  (tr:s.getReg .x19=BitVec.ofNat 64 tree)(lo:s.getMem 0#64=sk.extractLsb' 0 64)(hi:s.getMem 8#64=sk.extractLsb' 64 64)(i:Fin 46)(counter:s.getReg .x23=.ofNat 64 i.val)(l:Fin 4)(baseTag:s.getReg .x25=BitVec.ofNat 64 (45+256*l.val))(stop:s.getReg .x9=Lower.slot 258)(bump:s.getReg .x27=4096#64) :
  let t:=b1550 (b1520 s)
  Steps signImage s 15 18 t ∧ t.pc=0x155c#64 ∧ Lower.Input t sk l.val tree (258*i.val) ∧
   t.getReg .x14=Lower.slot 0 ∧ t.getReg .x9=Lower.slot 258 ∧ t.getReg .x27=4096#64 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
   (∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x) ∧ t.getReg .x13=BitVec.ofNat 64 (512*i.val) :=by
  let u:=b1520 s
  let t:=b1550 u
  have spU:u.getReg .x2=Lower.sp:=ss
  have U:Steps signImage s _ _ u:=b1520_steps s pc (by simp [Result.obligs,b1520Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,Lower.sp] <;> decide)
  have T:Steps signImage u _ _ t:=b1550_steps u rfl (by simp [Result.obligs,b1550Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,Lower.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat) : t.getMem x=s.getMem x:=by
    have d0 (v:MachineState) (stk:v.getReg .x2=Lower.sp) : (b1520 v).getMem x=v.getMem x:=by
      change memEval v b1520Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1520Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    have d1 (v:MachineState) (stk:v.getReg .x2=Lower.sp) : (b1550 v).getMem x=v.getMem x:=by
      change memEval v b1550Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1550Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    exact (d1 u spU).trans (d0 s ss)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b1550Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b1520Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,rfl,⟨ss,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b1520,b1550,Result.toState_getReg,Result.toState_getMem,
    b1520Sym.res,b1550Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,Lower.sp,Lower.src,Lower.slot,lo,hi,tr,counter,baseTag,stop,bump,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals first | rfl | (try fin_cases l) <;> fin_cases i <;> decide
#print axioms form
end ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderLower
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b15a0 (b1570 (writeHash (b155c s) a))

abbrev temps : List Reg := [.x5,.x10,.x11,.x12,.x14]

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
    (pa : t.getReg .x14=slot a) (pb : t.getReg .x9=slot b) :
    (b15a0 t).pc=(if a=b then 0x15a4#64 else 0x155c#64) := by
  change (if t.getReg .x14 != t.getReg .x9 then 0x155c#64 else 0x15a4#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x155c#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x9=slot endIdx) (inc : s.getReg .x27=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x15a4#64 else 0x155c#64) ∧
      t.getReg .x14=slot (j.val+1) ∧ t.getReg .x9=slot endIdx ∧ t.getReg .x27=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b155c s) raw
  let v:=b1570 u
  have ua : u.getReg .x14=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b15a0_steps v (by rfl) (by trivial)
  have st : v.getReg .x9=slot endIdx:=stop
  have add : u.getReg .x27=4096#64:=inc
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
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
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
  pc : t.pc=0x15a4#64
  ptr : t.getReg .x14=slot (j+n)
  stop : t.getReg .x9=slot (j+n)
  inc : t.getReg .x27=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved temps s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x15a4#64 else 0x155c#64)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x9=slot (j+n)) (inc : s.getReg .x27=4096#64) :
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
        have next:t.pc=(if n=0 then 0x15a4#64 else 0x155c#64) := by simpa only [k,eq] using atPc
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
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Lower
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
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
theorem query (s : MachineState) (pc : s.pc=0x13a4#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b13a4 s) ans ∧ t.pc=0x13b8 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b13a4 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+56=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+24=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b13a4_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b13b4_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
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

theorem step12 (s : MachineState) (p : s.pc=0x13b8) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x14=slot j) : Steps signImage s 12 12 (b13b8 s) := by
  apply b13b8_steps s p
  simp only [Result.obligs,b13b8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x14=slot j) :
    (∀ k : Fin 4,(b13b8 s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b13b8 s).getMem src=s.getMem src+s.getReg .x24 ∧
    (b13b8 s).getReg .x14=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b13b8 s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+56#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+56#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+56#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+56#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b13b8,b13b8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b13b8,b13b8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x14+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b13b8,b13b8Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopDeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem scalar_math(i:Fin 7):
  BitVec.ofNat 64 i.val*1056768#64+5382957#64=BitVec.ofNat 64 (45+256*3+4096*(1314+258*i.val)) ∧
  BitVec.ofNat 64 i.val <<< ((9#64).toNat%64)=BitVec.ofNat 64 (512*i.val):=by decide +revert +kernel
theorem form (s:MachineState)(sk:SecretKey)(tree:Nat)(pc:s.pc=0x136c#64)(ss:s.getReg .x2=TopDeep.sp)
  (tr:s.getReg .x19=BitVec.ofNat 64 tree)(lo:s.getMem 0#64=sk.extractLsb' 0 64)(hi:s.getMem 8#64=sk.extractLsb' 64 64)(i:Fin 7)(counter:s.getReg .x21=.ofNat 64 i.val)(factor:s.getReg .x22=0x102000#64)(first:s.getReg .x23=0x52232d#64)(stop:s.getReg .x25=TopDeep.slot 258)(bump:s.getReg .x24=4096#64) :
  let t:=b139c (b136c s)
  Steps signImage s 14 17 t ∧ t.pc=0x13a4#64 ∧ TopDeep.Input t sk 3 tree (1314+258*i.val) ∧
   t.getReg .x14=TopDeep.slot 0 ∧ t.getReg .x25=TopDeep.slot 258 ∧ t.getReg .x24=4096#64 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
   (∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x) ∧ t.getReg .x13=BitVec.ofNat 64 (512*i.val) :=by
  let u:=b136c s
  let t:=b139c u
  have spU:u.getReg .x2=TopDeep.sp:=ss
  have U:Steps signImage s _ _ u:=b136c_steps s pc (by simp [Result.obligs,b136cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,TopDeep.sp] <;> decide)
  have T:Steps signImage u _ _ t:=b139c_steps u rfl (by simp [Result.obligs,b139cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,TopDeep.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat) : t.getMem x=s.getMem x:=by
    have d0 (v:MachineState) (stk:v.getReg .x2=TopDeep.sp) : (b136c v).getMem x=v.getMem x:=by
      change memEval v b136cSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b136cSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    have d1 (v:MachineState) (stk:v.getReg .x2=TopDeep.sp) : (b139c v).getMem x=v.getMem x:=by
      change memEval v b139cSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b139cSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    exact (d1 u spU).trans (d0 s ss)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b139cSym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b136cSym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,rfl,⟨ss,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b136c,b139c,Result.toState_getReg,Result.toState_getMem,
    b136cSym.res,b139cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,TopDeep.sp,TopDeep.src,TopDeep.slot,lo,hi,tr,counter,factor,first,stop,bump,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  · exact (scalar_math i).1
  · exact (scalar_math i).2
#print axioms form
end ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopDeep
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b13e8 (b13b8 (writeHash (b13a4 s) a))

abbrev temps : List Reg := [.x5,.x10,.x11,.x12,.x14]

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
    (pa : t.getReg .x14=slot a) (pb : t.getReg .x25=slot b) :
    (b13e8 t).pc=(if a=b then 0x13ec#64 else 0x13a4#64) := by
  change (if t.getReg .x14 != t.getReg .x25 then 0x13a4#64 else 0x13ec#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x13a4#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x25=slot endIdx) (inc : s.getReg .x24=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x13ec#64 else 0x13a4#64) ∧
      t.getReg .x14=slot (j.val+1) ∧ t.getReg .x25=slot endIdx ∧ t.getReg .x24=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b13a4 s) raw
  let v:=b13b8 u
  have ua : u.getReg .x14=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b13e8_steps v (by rfl) (by trivial)
  have st : v.getReg .x25=slot endIdx:=stop
  have add : u.getReg .x24=4096#64:=inc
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
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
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
  pc : t.pc=0x13ec#64
  ptr : t.getReg .x14=slot (j+n)
  stop : t.getReg .x25=slot (j+n)
  inc : t.getReg .x24=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved temps s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x13ec#64 else 0x13a4#64)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x25=slot (j+n)) (inc : s.getReg .x24=4096#64) :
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
        have next:t.pc=(if n=0 then 0x13ec#64 else 0x13a4#64) := by simpa only [k,eq] using atPc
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
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopDeep
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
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
theorem query (s : MachineState) (pc : s.pc=0x1240#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b1240 s) ans ∧ t.pc=0x1254 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b1240 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+56=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+24=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b1240_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b1250_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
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

theorem step12 (s : MachineState) (p : s.pc=0x1254) (ss : s.getReg .x2=sp)
    (j : Fin 258) (a : s.getReg .x14=slot j) : Steps signImage s 12 12 (b1254 s) := by
  apply b1254_steps s p
  simp only [Result.obligs,b1254Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,a]
  clear a ss p s
  revert j
  decide +kernel

/-- The stores copy all four answer limbs and advance the input's PRF address by 4096. -/
theorem copy_words (s : MachineState) (ss : s.getReg .x2=sp) (j : Fin 258)
    (a : s.getReg .x14=slot j) :
    (∀ k : Fin 4,(b1254 s).getMem (slot j+BitVec.ofNat 64 (8*k.val)) =
        s.getMem (dst+BitVec.ofNat 64 (8*k.val))) ∧
    (b1254 s).getMem src=s.getMem src+s.getReg .x23 ∧
    (b1254 s).getReg .x14=slot (j+1 : Nat) ∧
    (∀ x, x≠src→(∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→(b1254 s).getMem x=s.getMem x) := by
  have geom:=valid_slots j
  have dis (k : Fin 4) : slot j+BitVec.ofNat 64 (8*k.val) ≠ src := (geom k).2 4
  have vd : (slot j+32#64)=slot (j+1 : Nat) := by simp [slot,←BitVec.ofNat_add];congr 1
  have d0 : slot j ≠ sp+56#64 := by simpa [src] using dis 0
  have d1 : slot j+8#64 ≠ sp+56#64 := dis 1
  have d2 : slot j+16#64 ≠ sp+56#64 := dis 2
  have d3 : slot j+24#64 ≠ sp+56#64 := dis 3
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [b1254,b1254Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval,d0,d1,d2,d3,BitVec.add_assoc]
  · simp [b1254,b1254Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,src,dst,BinOp.eval]
  · change s.getReg .x14+32#64=_;rw [a,vd]
  · intro x hs hr
    have h0:=hr 0;have h1:=hr 1;have h2:=hr 2;have h3:=hr 3
    simp [b1254,b1254Sym.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,ss,a,hs,src,dst] at hs h0 h1 h2 h3 ⊢
    simp_all

#print axioms valid_slots
#print axioms step12
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState)(sk:SecretKey)(tree:Nat)(pc:s.pc=0x1208#64)(ss:s.getReg .x2=TopFirst.sp)
  (tr:s.getReg .x19=BitVec.ofNat 64 tree)(lo:s.getMem 0#64=sk.extractLsb' 0 64)(hi:s.getMem 8#64=sk.extractLsb' 64 64)(i:Fin 5)(counter:s.getReg .x21=.ofNat 64 i.val)(factor:s.getReg .x22=0x102000#64)(stop:s.getReg .x24=TopFirst.slot 258)(bump:s.getReg .x23=4096#64) :
  let t:=b1238 (b1208 s)
  Steps signImage s 14 17 t ∧ t.pc=0x1240#64 ∧ TopFirst.Input t sk 3 tree (258*i.val) ∧
   t.getReg .x14=TopFirst.slot 0 ∧ t.getReg .x24=TopFirst.slot 258 ∧ t.getReg .x23=4096#64 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
   (∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x) ∧ t.getReg .x13=BitVec.ofNat 64 (512*i.val) :=by
  let u:=b1208 s
  let t:=b1238 u
  have spU:u.getReg .x2=TopFirst.sp:=ss
  have U:Steps signImage s _ _ u:=b1208_steps s pc (by simp [Result.obligs,b1208Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,TopFirst.sp] <;> decide)
  have T:Steps signImage u _ _ t:=b1238_steps u rfl (by simp [Result.obligs,b1238Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,TopFirst.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat) : t.getMem x=s.getMem x:=by
    have d0 (v:MachineState) (stk:v.getReg .x2=TopFirst.sp) : (b1208 v).getMem x=v.getMem x:=by
      change memEval v b1208Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1208Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    have d1 (v:MachineState) (stk:v.getReg .x2=TopFirst.sp) : (b1238 v).getMem x=v.getMem x:=by
      change memEval v b1238Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1238Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl
      all_goals simp only [Addr.eval,E.eval,stk];intro e;rw [e] at out;exact absurd out (by decide)
    exact (d1 u spU).trans (d0 s ss)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b1238Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b1208Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,rfl,⟨ss,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b1208,b1238,Result.toState_getReg,Result.toState_getMem,
    b1208Sym.res,b1238Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,TopFirst.sp,TopFirst.src,TopFirst.slot,lo,hi,tr,counter,factor,stop,bump,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals first | rfl | (try fin_cases l) <;> fin_cases i <;> decide
#print axioms form
end ShrincsGolfCandidate.Caps2833.Signer.Stage.HeaderTopFirst
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b1284 (b1254 (writeHash (b1240 s) a))

abbrev temps : List Reg := [.x5,.x10,.x11,.x12,.x14]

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
    (pa : t.getReg .x14=slot a) (pb : t.getReg .x24=slot b) :
    (b1284 t).pc=(if a=b then 0x1288#64 else 0x1240#64) := by
  change (if t.getReg .x14 != t.getReg .x24 then 0x1240#64 else 0x1288#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x1240#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x24=slot endIdx) (inc : s.getReg .x23=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x1288#64 else 0x1240#64) ∧
      t.getReg .x14=slot (j.val+1) ∧ t.getReg .x24=slot endIdx ∧ t.getReg .x23=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b1240 s) raw
  let v:=b1254 u
  have ua : u.getReg .x14=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b1284_steps v (by rfl) (by trivial)
  have st : v.getReg .x24=slot endIdx:=stop
  have add : u.getReg .x23=4096#64:=inc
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
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirst
end
