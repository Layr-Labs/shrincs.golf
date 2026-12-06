import ShrincsGolfCandidate.Caps2833.Signer.TreeRound
import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.Signer.HeapLayout

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def temps : List Reg := [.x5,.x9,.x10,.x11,.x12,.x18,.x21,.x24,.x25,.x31]

theorem merge_regs (s:MachineState) (raw:Logical.Dig) : RegsPreserved temps s (finalState s raw) :=by
  intro r h
  have p16e0 (u:MachineState) : (b16e0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b16e0Sym.res.st) (by decide +kernel) u _ r h
  have p1710 (u:MachineState) : (b1710 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1710Sym.res.st) (by decide +kernel) u _ r h
  have p1740 (u:MachineState) : (b1740 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1740Sym.res.st) (by decide +kernel) u _ r h
  have p1760 (u:MachineState) : (b1760 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1760Sym.res.st) (by decide +kernel) u _ r h
  have p1790 (u:MachineState) : (b1790 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1790Sym.res.st) (by decide +kernel) u _ r h
  have p17c0 (u:MachineState) : (b17c0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b17c0Sym.res.st) (by decide +kernel) u _ r h
  have q: (writeHash (beforeHash s) raw).getReg r=(beforeHash s).getReg r:=writeHash_getReg _ _ _
  exact (p17c0 _).trans ((p1790 _).trans ((p1760 _).trans (q.trans ((p1740 _).trans ((p1710 _).trans (p16e0 _))))))

#check merge_regs
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

def cursor (i j : Nat) (k : Fin 3) : Word := arena (i+j)+BitVec.ofNat 64 (8*k.val)
def region (i n : Nat) (x : Word) : Prop := ∃j,j<n ∧ ∃ k : Fin 3,x=cursor i j k
def frame (s t:MachineState) (p n:Nat) : Prop :=
  ∀ x,scratchOutside x→(∀k:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*k.val))→
    ¬region p n x→t.getMem x=s.getMem x
def input (s:MachineState) (base j n:Nat) (v:Nat→Logical.Dig) : Prop :=
  ∀k,j≤k→k<j+n→has s (2*(base+k)) (v (2*k)) ∧ has s (2*(base+k)+1) (v (2*k+1))
def output (s:MachineState) : Nat→List Logical.Dig→Prop
  | _,[]=>True
  | p,v::vs=>has s p v ∧ output s (p+1) vs

theorem next (p n:Nat) (x:Word) :
    region p (n+1) x ↔ (∃ i : Fin 3,x=cursor p 0 i) ∨ region (p+1) n x := by
  constructor
  · rintro ⟨j,hj,b,h⟩;cases j with
    | zero=>exact .inl ⟨b,h⟩
    | succ j=>exact .inr ⟨j,by omega,b,by simpa only [cursor,show p+(j+1)=p+1+j by omega] using h⟩
  · rintro (⟨b,h⟩|⟨j,hj,b,h⟩)
    · exact ⟨0,by omega,b,h⟩
    · exact ⟨j+1,by omega,b,by simpa only [cursor,show p+1+j=p+(j+1) by omega] using h⟩

private theorem numeric (i : Nat) (k:Fin 3) (sm:i<2048) :
    (arena i+BitVec.ofNat 64 (8*k.val)).toNat=0x20000+24*i+8*k.val := by
  have sk:=k.isLt
  simp only [arena,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem readFrame {s t:MachineState} (idx p n:Nat) (hi:idx<2048) (ho:p+n≤2048)
    (miss:idx < p ∨ p+n ≤ idx) (f:frame s t p n) (v:Logical.Dig) (old:has s idx v) : has t idx v := by
  have ext(k:Fin 3) : t.getMem (arena idx+BitVec.ofNat 64 (8*k.val))=s.getMem (arena idx+BitVec.ofNat 64 (8*k.val)):=by
    let x:=arena idx+BitVec.ofNat 64 (8*k.val)
    have low:x.toNat<0x30000:=(span ⟨idx,hi⟩ k).2
    have sc:scratchOutside x:=Or.inl (lt_trans low (by decide))
    apply f _ sc
    · intro b eq;have rb:∀a:Fin 4,0x30000≤(rootBuffer+BitVec.ofNat 64 (8*a.val)).toNat:=by decide +kernel
      change x=_ at eq;rw [eq] at low;exact (Nat.not_lt.mpr (rb b)) low
    · rintro ⟨j,hj,a,h⟩
      have vv:=congrArg BitVec.toNat h
      rw [numeric idx k hi] at vv
      simp only [cursor,numeric (p+j) a (by omega)] at vv
      have A:=k.isLt;have B:=a.isLt;omega
  have x0:t.getMem (arena idx)=s.getMem (arena idx):=by simpa using ext 0
  have x8:t.getMem (arena idx+8)=s.getMem (arena idx+8):=ext 1
  have x16:t.getMem (arena idx+16)=s.getMem (arena idx+16):=ext 2
  unfold has;rw [x0,x8,x16];exact old

theorem single {s t:MachineState} {p:Nat}
    (h:∀x,scratchOutside x→(∀k:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*k.val))→
      checkOutside p x→t.getMem x=s.getMem x) : frame s t p 1 := by
  intro x sc rb no;apply h _ sc rb
  refine ⟨fun e=>no ⟨0,by decide,0,by simpa [cursor] using e⟩,
    fun e=>no ⟨0,by decide,1,by change x=arena (p+0)+8#64;rw [Nat.add_zero];exact e⟩,
    fun e=>no ⟨0,by decide,2,by change x=arena (p+0)+16#64;rw [Nat.add_zero];exact e⟩⟩

theorem join {s u t:MachineState} {p n:Nat} (head:frame s u p 1) (rest:frame u t (p+1) n) :
    frame s t p (n+1) := by
  intro x sc rb no
  have m:=not_or.mp (fun h=>no ((next p n x).2 h))
  apply (rest x sc rb m.2).trans (head x sc rb ?_)
  rintro ⟨j,hj,k,hk⟩
  have eq:j=0:=by omega
  exact m.1 ⟨k,eq ▸ hk⟩

#check readFrame
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def tag (l level j : Nat) : Word := .ofNat 64 (32+256*l+4096*level+65536*j)
structure Cursor (s : MachineState) (l level tree base j n : Nat) extends Fixed s tree where
  first : s.getReg .x24=.ofNat 64 (2*(base+j))
  parent : s.getReg .x31=.ofNat 64 (base+j)
  domain : s.getReg .x25=tag l level j
  delta : s.getReg .x29=65536#64
  left : s.getReg .x21=.ofNat 64 n

private theorem eqs (s:MachineState) (raw:Logical.Dig) :
   let u:=finalState s raw
   u.getReg .x24=s.getReg .x24+2#64 ∧ u.getReg .x31=s.getReg .x31+1#64 ∧
   u.getReg .x25=s.getReg .x25+s.getReg .x29 ∧ u.getReg .x21=s.getReg .x21+0xffffffffffffffff#64 ∧
   u.getReg .x29=s.getReg .x29 := by
  let a:=beforeHash s
  let b:=writeHash a raw
  have t24:b.getReg .x24=s.getReg .x24:=writeHash_getReg _ _ _
  have t31:b.getReg .x31=s.getReg .x31:=writeHash_getReg _ _ _
  have t25:b.getReg .x25=s.getReg .x25:=writeHash_getReg _ _ _
  have t29:b.getReg .x29=s.getReg .x29:=writeHash_getReg _ _ _
  have t21:b.getReg .x21=s.getReg .x21:=writeHash_getReg _ _ _
  exact ⟨congrArg (·+2#64) t24,congrArg (·+1#64) t31,congrArg₂ (·+·) t25 t29,congrArg (·+0xffffffffffffffff#64) t21,t29⟩

private theorem fixed_next (s : MachineState) (raw:Logical.Dig) (tree : Nat) (f:Fixed s tree) :
    Fixed (finalState s raw) tree := by
  let a:=beforeHash s
  let b:=writeHash a raw
  have good (r:Reg) : b.getReg r=a.getReg r:=writeHash_getReg _ _ _
  exact ⟨(good .x2).trans f.stack,(good .x17).trans f.stride,(good .x6).trans f.pool,(good .x19).trans f.site,
   (good .x20).trans f.root,(good .x7).trans f.modulus,(good .x28).trans f.factor⟩

private theorem bump (l level j : Nat) : tag l level j+65536#64=tag l level (j+1) := by
  unfold tag
  change BitVec.ofNat 64 _+BitVec.ofNat 64 65536=_
  rw [←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

private theorem dec (n:Nat) : BitVec.ofNat 64 (n+1)+0xffffffffffffffff#64=BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem cursor_step {s:MachineState} (raw:Logical.Dig) {l level tree base j n:Nat} (c:Cursor s l level tree base j (n+1)) :
    Cursor (finalState s raw) l level tree base (j+1) n := by
  obtain ⟨f,p,d,r,i⟩:=eqs s raw
  rw [c.first] at f;rw [c.parent] at p;rw [c.domain,c.delta] at d;rw [c.left] at r
  refine ⟨fixed_next s raw tree c.toFixed,?_,?_,?_,i.trans c.delta,?_⟩
  · rw [f];change BitVec.ofNat 64 (2*(base+j))+BitVec.ofNat 64 2=_
    rw [←BitVec.ofNat_add,show 2*(base+j)+2=2*(base+(j+1)) by omega]
  · rw [p];change BitVec.ofNat 64 (base+j)+BitVec.ofNat 64 1=_
    rw [←BitVec.ofNat_add,Nat.add_assoc]
  · exact d.trans (bump l level j)
  · exact r.trans (dec n)

theorem countdown (n : Nat) (small:n<2048) :
    (BitVec.ofNat 64 (n+1)+0xffffffffffffffff#64=0#64) ↔ n=0 := by
  rw [dec]
  constructor
  · intro eq;have val:=congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at val;omega
  · rintro rfl;rfl

#check cursor_step
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev partialRow (l:Fin 4) (h:Fin 10) := l.val=3 ∧ h.val=8
def extent (l:Fin 4) (h:Fin 10) := if partialRow l h then 62 else 2^h.val
def path (s:MachineState) (l:Fin 4) (h:Fin 10) :=
  if partialRow l h then b16c8 (b16b0 s) else b16d0 (b16b0 s)
abbrev enterRow (s:MachineState) (l:Fin 4) (h:Fin 10) := b16d8 (path s l h)

structure Entry (s:MachineState) (l:Fin 4) (d tree:Nat) (h:Fin 10) extends Fixed s tree where
  rem : s.getReg .x22=.ofNat 64 (h.val+1)
  test : s.getReg .x15=BitVec.ofNat 64 l.val ^^^ 3#64
  one : s.getReg .x16=1#64
  msg : s.getReg .x14=tag l.val d 0
  strideTag : s.getReg .x29=65536#64

theorem fork (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (pre:Entry s l d tree h) :
    (b16b0 s).pc=(if partialRow l h then 0x16c8#64 else 0x16d0#64) ∧
    (b16b0 s).getReg .x31=BitVec.ofNat 64 (2^h.val) :=by
  simp only [b16b0,b16b0Sym.res,Result.toState_pc,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,
    pre.test,pre.one,pre.rem]
  clear pre s d tree
  decide +revert +kernel

theorem incoming (s:MachineState) (pc:s.pc=0x16b0#64) (l:Fin 4) (h:Fin 10) (d tree:Nat) (pre:Entry s l d tree h) :
    Steps signImage s 10 10 (enterRow s l h) ∧ (enterRow s l h).pc=0x16e0#64 :=by
  have act:=b16b0_steps s pc (by trivial)
  have f:=(fork s l h d tree pre).1
  by_cases cut:partialRow l h
  · rw [if_pos cut] at f
    have mid:=b16c8_steps (b16b0 s) f (by trivial)
    have tail:=b16d8_steps (b16c8 (b16b0 s)) rfl (by trivial)
    simpa only [enterRow,path,if_pos cut] using And.intro ((act.trans mid).trans tail) (show (b16d8 (b16c8 (b16b0 s))).pc=0x16e0#64 from rfl)
  · rw [if_neg cut] at f
    have mid:=b16d0_steps (b16b0 s) f (by trivial)
    have tail:=b16d8_steps (b16d0 (b16b0 s)) rfl (by trivial)
    simpa only [enterRow,path,if_neg cut] using And.intro ((act.trans mid).trans tail) (show (b16d8 (b16d0 (b16b0 s))).pc=0x16e0#64 from rfl)

theorem bounds (l:Fin 4) (h:Fin 10) : 0<extent l h ∧ extent l h≤2^h.val ∧ 2^h.val+extent l h≤1024 :=by
  decide +revert +kernel

#check incoming
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection OracleSpec OracleComp
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev message (l tree d : Nat) (v:Nat→Logical.Dig) (j:Nat) := Logical.mergeQuery l d j tree
  (Logical.project 112 (v (2*j))) (Logical.project 112 (v (2*j+1)))

structure Done (s t:MachineState) (l tree d base j n:Nat) (xs:List Logical.Dig) (z:ExecCost) : Prop where
  pc : t.pc=0x17dc#64
  cursor : Cursor t l d tree base (j+n) 0
  values : output t (base+j) xs
  length : xs.length=n
  side : frame s t (base+j) n
  regs : RegsPreserved temps s t
  bill : z=⟨63*n,(83+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem run (s:MachineState) (l tree d base j n:Nat) (v:Nat→Logical.Dig)
    (lo:0<base) (slots:base+j+n≤1024) (width:j+n≤base)
    (pc:s.pc=if n=0 then 0x17dc#64 else 0x16e0#64)
    (r:Cursor s l d tree base j n) (values:input s base j n v) :
    SimRun signImage s (batch (fun k=>ask (message l tree d v k)) n j) (63*n) (fun t xs z=>Done s t l tree d base j n xs z) := by
  induction n generalizing s j with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List Logical.Dig) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,r,trivial,rfl,fun _ _ _ _=>rfl,RegsPreserved.refl _ _,rfl⟩
  | succ n ih=>
    let a:Fin 2047:=⟨2*(base+j),by omega⟩
    let b:Fin 2048:=⟨base+j,by omega⟩
    obtain ⟨left,right⟩:=values j (by omega) (by omega)
    have one:=merge_round s (by simpa using pc) l d j tree r.toFixed a b r.first r.parent r.domain (v (2*j)) (v (2*j+1)) left right
    let cont (x:Logical.Dig) : OracleComp HashSpec (List Logical.Dig) := do
      let xs ← batch (fun k=>ask (message l tree d v k)) n (j+1)
      pure (x::xs)
    have all:=one.bind (m₂:=63*n) (ideal₂:=cont)
      (P₂:=fun t raw _ u ys c=>∃xs,ys=raw::xs ∧ Done t u l tree d base (j+1) n xs c) (fun t raw fee pr _=>by
        obtain ⟨rfl,_,side,branch,_⟩:=pr
        have f:frame _ _ (base+j) 1:=single side
        have addr:(finalState s raw).pc=(if n=0 then 0x17dc#64 else 0x16e0#64):=by
          rw [branch,r.left]
          by_cases done:n=0
          · rw [if_pos ((countdown n (by omega)).2 done),if_pos done]
          · rw [if_neg (fun eq=>done ((countdown n (by omega)).1 eq)),if_neg done]
        have live:input (finalState s raw) base (j+1) n v:=by
          intro k lb ub
          obtain ⟨vl,vr⟩:=values k (by omega) (by omega)
          exact ⟨readFrame _ _ _ (by omega) (by omega) (Or.inr (by omega)) f _ vl,
                 readFrame _ _ _ (by omega) (by omega) (Or.inr (by omega)) f _ vr⟩
        have rest:=ih (finalState s raw) (j+1) (by omega) (by omega) addr (cursor_step raw r) live
        have mapped:=rest.map (fun xs:List Logical.Dig=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply all.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨act,node,side,_,rfl⟩,_,⟨xs,rfl,re⟩,_,rfl⟩ _
    have tail:frame u t (base+j+1) n:=by simpa only [Nat.add_assoc] using re.side
    have head:=readFrame (base+j) (base+j+1) n (by omega) (by omega) (Or.inl (by omega)) tail raw node
    refine ⟨re.pc,by simpa only [show j+1+n=j+(n+1) by omega] using re.cursor,
      ⟨head,by simpa only [Nat.add_assoc] using re.values⟩,by simp [re.length],join (single side) tail,?_,?_⟩
    · intro q nq;exact (re.regs q nq).trans ((congrArg (fun u:MachineState=>u.getReg q) act).trans (merge_regs s raw q nq))
    rw [re.bill];simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#check run
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def initTemps : List Reg := [.x10,.x21,.x22,.x24,.x25,.x30,.x31]

theorem entry_regs (s:MachineState) (l:Fin 4) (h:Fin 10) : RegsPreserved initTemps s (enterRow s l h) :=by
  intro q nq
  have a(u:MachineState):(b16b0 u).getReg q=u.getReg q:=SymState.regsPreserved (st:=b16b0Sym.res.st) (by decide +kernel) u _ q nq
  have b(u:MachineState):(b16c8 u).getReg q=u.getReg q:=SymState.regsPreserved (st:=b16c8Sym.res.st) (by decide +kernel) u _ q nq
  have c(u:MachineState):(b16d0 u).getReg q=u.getReg q:=SymState.regsPreserved (st:=b16d0Sym.res.st) (by decide +kernel) u _ q nq
  have d(u:MachineState):(b16d8 u).getReg q=u.getReg q:=SymState.regsPreserved (st:=b16d8Sym.res.st) (by decide +kernel) u _ q nq
  by_cases cut:partialRow l h
  · rw [enterRow,path,if_pos cut];exact (d _).trans ((b _).trans (a s))
  · rw [enterRow,path,if_neg cut];exact (d _).trans ((c _).trans (a s))

theorem entry_mem (s:MachineState) (l:Fin 4) (h:Fin 10) (a:Word) : (enterRow s l h).getMem a=s.getMem a :=by
  by_cases cut:partialRow l h
  · rw [enterRow,path,if_pos cut];rfl
  · rw [enterRow,path,if_neg cut];rfl

theorem count_reg (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (pre:Entry s l d tree h) :
    (path s l h).getReg .x21 = .ofNat 64 (extent l h) :=by
  have ex:=(fork s l h d tree pre).2
  by_cases cut:partialRow l h
  · simp only [path,extent,if_pos cut];rfl
  · simp only [path,extent,if_neg cut]
    change (((b16b0 s).getReg .x31<<<32)>>>32)=_
    rw [ex];clear pre ex s l d tree cut
    decide +revert +kernel

theorem cursor_at (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (pre:Entry s l d tree h) :
    Cursor (enterRow s l h) l.val d tree (2^h.val) 0 (extent l h) :=by
  let t:=enterRow s l h
  have keep(q:Reg)(n:q∉initTemps):t.getReg q=s.getReg q:=entry_regs s l h q n
  have base:(path s l h).getReg .x31=.ofNat 64 (2^h.val):=by
    obtain ⟨_,v⟩:=fork s l h d tree pre
    by_cases cut:partialRow l h
    · rw [path,if_pos cut];exact v
    · rw [path,if_neg cut];exact v
  have label:(path s l h).getReg .x14=tag l.val d 0:= (keep _ (by decide)).trans pre.msg
  have f:Fixed t tree:=⟨(keep _ (by decide)).trans pre.stack,(keep _ (by decide)).trans pre.stride,
     (keep _ (by decide)).trans pre.pool,(keep _ (by decide)).trans pre.site,(keep _ (by decide)).trans pre.root,
     (keep _ (by decide)).trans pre.modulus,(keep _ (by decide)).trans pre.factor⟩
  have par:t.getReg .x31=.ofNat 64 (2^h.val+0):=by rw [Nat.add_zero];exact base
  refine ⟨f,?_,par,label,(keep _ (by decide)).trans pre.strideTag,count_reg s l h d tree pre⟩
  change (path s l h).getReg .x31<<<1=_
  rw [base,Nat.add_zero]
  clear par s l d tree pre keep f base label t
  decide +revert +kernel

#check cursor_at
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
structure Carries (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) extends Fixed s tree where
  rem : s.getReg .x22=.ofNat 64 h.val
  original : s.getReg .x30=.ofNat 64 (h.val+1)
  test : s.getReg .x15=BitVec.ofNat 64 l.val ^^^ 3#64
  one : s.getReg .x16=1#64
  msg : s.getReg .x14=tag l.val d 0
  strideTag : s.getReg .x29=65536#64
  stepTag : s.getReg .x13=4096#64

theorem init_carries (s:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (arg:Entry s l d tree h)
    (delta:s.getReg .x13=4096#64) : Carries (enterRow s l h) l h d tree :=by
  let t:=enterRow s l h
  have keep(q:Reg)(n:q∉initTemps):t.getReg q=s.getReg q:=entry_regs s l h q n
  have f:=(cursor_at s l h d tree arg).toFixed
  have counters:(b16b0 s).getReg .x22=.ofNat 64 h.val ∧ (b16b0 s).getReg .x30=.ofNat 64 (h.val+1):=by
    constructor
    · change s.getReg .x22+0xffffffffffffffff#64=_
      rw [arg.rem,BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
    · exact arg.rem
  have eqs:t.getReg .x22=.ofNat 64 h.val ∧ t.getReg .x30=.ofNat 64 (h.val+1):=by
    by_cases cut:partialRow l h
    · simp only [t,enterRow,path,if_pos cut];exact counters
    · simp only [t,enterRow,path,if_neg cut];exact counters
  exact ⟨f,eqs.1,eqs.2,(keep _ (by decide)).trans arg.test,(keep _ (by decide)).trans arg.one,
    (keep _ (by decide)).trans arg.msg,(keep _ (by decide)).trans arg.strideTag,(keep _ (by decide)).trans delta⟩

theorem Carries.keep {s t:MachineState} {l:Fin 4} {h:Fin 10} {d tree:Nat} (old:Carries s l h d tree)
    (f:Fixed t tree) (kept:RegsPreserved temps s t) : Carries t l h d tree :=
  ⟨f,(kept _ (by decide)).trans old.rem,(kept _ (by decide)).trans old.original,(kept _ (by decide)).trans old.test,
   (kept _ (by decide)).trans old.one,(kept _ (by decide)).trans old.msg,(kept _ (by decide)).trans old.strideTag,
   (kept _ (by decide)).trans old.stepTag⟩

theorem close (s:MachineState) (p:s.pc=0x17dc#64) (l:Fin 4) (h:Fin 10) (d tree:Nat) (arg:Carries s l h d tree) :
    Steps signImage s 2 2 (b17dc s) ∧ (b17dc s).pc=(if h.val=0 then 0x17e4#64 else 0x16b0#64) ∧
    (b17dc s).getReg .x14=tag l.val (d+1) 0 ∧ (∀x,(b17dc s).getMem x=s.getMem x) :=by
  refine ⟨b17dc_steps s p (by trivial),?_,?_,fun _=>rfl⟩
  · simp only [b17dc,b17dcSym.res,Result.toState_pc,E.eval,CmpOp.eval,arg.one,arg.original]
    clear p arg s d tree l;decide +revert +kernel
  · change s.getReg .x14+s.getReg .x13=_
    rw [arg.msg,arg.stepTag];unfold tag
    change BitVec.ofNat 64 _+BitVec.ofNat 64 4096=_
    rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega

#check close
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def base (r:Bool) (k:Fin 4) (d:Nat) := 2^(height r k.val-d)
def Ready (s:MachineState) (r:Bool) (k:Fin 4) (d:Nat) (rows:Rows) :=
  ∀a,a≤d→∀i,Live r k.val a i→has s (base r k a+i) (rows a i)
def Tail (s:MachineState) (k:Fin 4) (leaves:List LeafResult) :=
  k.val = 3 → ∀ i : Nat, 62 ≤ i → i < 256 → has s (256+i) ((leaves[i+62]?).getD default).raw
def Loaded (s:MachineState) (r:Bool) (k:Fin 4) (leaves:List LeafResult) :=
  ∀i,i<leafCount r k.val→has s (Heap.leaf r k.val i) ((leaves[i]?).getD default).raw

theorem initial {s:MachineState} {r:Bool} {k:Fin 4} {leaves:List LeafResult} (inputs:Loaded s r k leaves):
    Ready s r k 0 (fun _ i=>((leaves[i]?).getD default).raw) ∧ Tail s k leaves:=by
  constructor
  · intro a ha i live
    have z:a=0:=by omega
    subst a
    have hi:=live_zero r k.val i live
    by_cases top:k.val=3
    · have range:i<124:=by simpa [Live,top] using live
      simpa [Heap.leaf,top,range,base,height] using inputs i hi
    · simpa [Heap.leaf,top,base] using inputs i hi
  · intro top j lo hi
    have sz:j+62<leafCount r k.val:=by simpa [leafCount,top] using (show j+62<318 by omega)
    have no:¬j+62<124:=by omega
    simpa [Heap.leaf,top,no,show 256+(j+62)-62=256+j by omega] using inputs (j+62) sz

theorem capacity (r:Bool) (k:Fin 4) : height r k.val≤10 ∧ 2^height r k.val≤1024 :=by
  cases r <;>fin_cases k <;>decide +kernel

theorem frame_input (s:MachineState) (r:Bool) (k:Fin 4) (d:Nat) (active:d<height r k.val) (rows:Rows)
    (ready:Ready s r k d rows) : Row.input s (base r k (d+1)) 0 (rowWidth r k.val (d+1)) (rows d) :=by
  intro i _ hi
  simp only [Nat.zero_add] at hi
  have split:2*base r k (d+1)=base r k d:=by
    unfold base
    rw [show height r k.val-d=(height r k.val-(d+1))+1 by omega,pow_succ,Nat.mul_comm]
  have ltBase:i<base r k (d+1):=by
    by_cases special:k.val=3 ∧ d+1=1
    · have dz:d=0:=by omega
      simp [rowWidth,special] at hi
      simpa [base,height,special.1,dz] using (show i<256 by omega)
    · simpa only [rowWidth,if_neg special,base] using hi
  have live:Live r k.val (d+1) i:=by simpa [Live,base] using ltBase
  have no:¬(k.val=3 ∧ d=0 ∧ 62 ≤ i):=by rintro ⟨top,rfl,lo⟩;simp [rowWidth,top] at hi;omega
  obtain ⟨left,right,_⟩:=live_children r k.val d i active live no
  have eq:2*(base r k (d+1)+i)=base r k d+2*i:=by omega
  rw [eq,show base r k d+2*i+1=base r k d+(2*i+1) by omega]
  exact ⟨ready d le_rfl _ left,ready d le_rfl _ right⟩

theorem output_get {t:MachineState} (p:Nat) (xs:List Dig) (made:Row.output t p xs) (i:Nat) (hi:i<xs.length) :
    has t (p+i) ((xs[i]?).getD 0):=by
  induction xs generalizing p i with
  | nil=>simp at hi
  | cons a xs ih=>
    cases i with
    | zero=>simpa only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some] using made.1
    | succ i=>simpa only [show p+(i+1)=p+1+i by omega,List.getElem?_cons_succ] using ih (p+1) made.2 i (by simp at hi;omega)

#check initial
#check frame_input
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem live_base (r:Bool) (k:Fin 4) (d i:Nat) (alive:Live r k.val d i):i<base r k d:=by
  by_cases special:k.val=3 ∧ d=0
  · have den:base r k d=512:=by simp [base,height,special.1,special.2]
    simp [Live,special] at alive;rw [den];omega
  · simpa [Live,special,base] using alive

theorem limits (r:Bool) (k:Fin 4) (d:Nat) (active:d<height r k.val) :
    rowWidth r k.val (d+1)≤base r k (d+1) ∧ 2*base r k (d+1)=base r k d ∧ base r k d≤1024:=by
  have cap:2^(height r k.val-d)≤2^height r k.val:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  refine ⟨?_,?_,cap.trans (capacity r k).2⟩
  · by_cases cut:k.val=3 ∧ d+1=1
    · have z:d=0:=by omega
      simp [rowWidth,cut,base,height,cut.1,z]
    · simp only [rowWidth,if_neg cut,base,le_refl]
  · unfold base;rw [show height r k.val-d=(height r k.val-(d+1))+1 by omega,pow_succ,Nat.mul_comm]

abbrev updated (k:Fin 4) (d:Nat) (entries:Rows) (leaves:List LeafResult) (xs:List Dig) :=storeRow entries (d+1)
  (fun i=>if k.val=3 ∧ d=0 ∧ 62 ≤ i then ((leaves[i+62]?).getD default).raw else (xs[i]?).getD 0)

theorem commit {s t:MachineState} (r:Bool) (k:Fin 4) (d:Nat) (active:d<height r k.val) (rows:Rows)
    (leaves:List LeafResult) (xs:List Dig) (ready:Ready s r k d rows) (carry:Tail s k leaves)
    (n:xs.length=rowWidth r k.val (d+1)) (written:Row.output t (base r k (d+1)) xs)
    (frame:Row.frame s t (base r k (d+1)) (rowWidth r k.val (d+1))) :
    Ready t r k (d+1) (updated k d rows leaves xs) ∧ Tail t k leaves :=by
  obtain ⟨width,double,capacity0⟩:=limits r k d active
  have stop:base r k (d+1)+rowWidth r k.val (d+1)≤2048:=by omega
  have shallow : Tail t k leaves:=by
    intro top j lo hi
    have old:=carry top j lo hi
    apply Row.readFrame _ _ _ (by omega) stop _ frame _ old
    refine Or.inr ?_
    by_cases first:d=0
    · subst d;simp [base,height,rowWidth,top];omega
    · have bound:base r k d ≤ 256:=by
        unfold base;rw [show height r k.val=9 by simp [height,top]]
        change 2^(9-d)≤2^8
        apply Nat.pow_le_pow_right (by decide);omega
      omega
  refine ⟨?_,shallow⟩
  intro a ha i live
  by_cases current:a=d+1
  · subst a
    simp only [updated,storeRow,if_true]
    by_cases special:k.val=3 ∧ d=0 ∧ 62 ≤ i
    · obtain ⟨top,rfl,lo⟩:=special
      have size:=live_base _ _ _ _ live
      simp [base,height,top,lo] at size ⊢
      exact shallow top i lo size
    · rw [if_neg special]
      apply output_get _ _ written i
      rw [n];exact (live_children r k.val d i active live special).2.2
  · have earlier:a≤d:=by omega
    simp only [updated,storeRow,if_neg current]
    have bound:base r k a≤1024:=by
      have up:2^(height r k.val-a)≤2^height r k.val:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      exact up.trans (capacity r k).2
    have far:base r k d≤base r k a:=by apply Nat.pow_le_pow_right (by decide);omega
    have valid:=live_base r k a i live
    exact Row.readFrame _ _ _ (by omega) stop (Or.inr (by omega)) frame _ (ready a earlier i live)

#check commit
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection OracleSpec OracleComp
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem read_node {s t:MachineState} (mem:∀a,t.getMem a=s.getMem a) (n:Nat) (raw:Logical.Dig)
    (held:has s n raw) : has t n raw:=by unfold has;rw [mem,mem,mem];exact held

theorem out_mem {s t:MachineState} (mem:∀a,t.getMem a=s.getMem a) (base:Nat) (xs:List Logical.Dig)
    (held:output s base xs) : output t base xs:=by
  induction xs generalizing base with
  | nil=>trivial
  | cons a xs ih=>exact ⟨read_node mem base a held.1,ih (base+1) held.2⟩

theorem final_carries (s:MachineState) (p:s.pc=0x17dc#64) (l:Fin 4) (h:Fin 10) (d tree:Nat) (f:Carries s l h d tree) :
    Carries (b17dc s) l h (d+1) tree:=by
  have keep(q:Reg)(h:q∉[Reg.x14]):(b17dc s).getReg q=s.getReg q:=
    SymState.regsPreserved (st:=b17dcSym.res.st) (by decide +kernel) s _ q h
  have msg:=(close s p l h d tree f).2.2.1
  exact ⟨⟨(keep _ (by decide)).trans f.stack,(keep _ (by decide)).trans f.stride,(keep _ (by decide)).trans f.pool,
        (keep _ (by decide)).trans f.site,(keep _ (by decide)).trans f.root,(keep _ (by decide)).trans f.modulus,
        (keep _ (by decide)).trans f.factor⟩,(keep _ (by decide)).trans f.rem,(keep _ (by decide)).trans f.original,
     (keep _ (by decide)).trans f.test,(keep _ (by decide)).trans f.one,msg,(keep _ (by decide)).trans f.strideTag,
     (keep _ (by decide)).trans f.stepTag⟩

structure SegmentDone (s t:MachineState) (l:Fin 4) (h:Fin 10) (d tree:Nat) (xs:List Logical.Dig) (z:ExecCost) : Prop where
  pc : t.pc=if h.val=0 then 0x17e4#64 else 0x16b0#64
  control : Carries t l h (d+1) tree
  values : output t (2^h.val) xs
  length : xs.length=extent l h
  side : frame s t (2^h.val) (extent l h)
  keepLayer : t.getReg .x8=s.getReg .x8
  keepSelected : t.getReg .x26=s.getReg .x26
  raw : extent l h=1 → rawAt t rootBuffer (xs.headD 0)
  fees : z=⟨12+63*extent l h,12+(83+ORACLE_QUERY_RISCV_CYCLES)*extent l h,extent l h,extent l h⟩
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Mode (s:MachineState) (r:Bool) (k:Fin 4) (d tree:Nat) extends Fixed s tree where
  left : s.getReg .x22=BitVec.ofNat 64 (height r k.val-d)
  test : s.getReg .x15=BitVec.ofNat 64 k.val ^^^ 3#64
  one : s.getReg .x16=1#64
  label : s.getReg .x14=tag k.val (d+1) 0
  strideTag : s.getReg .x29=65536#64
  stepTag : s.getReg .x13=4096#64

def index (r:Bool) (k:Fin 4) (d:Nat) : Fin 10:=⟨height r k.val-(d+1),by have b:=(capacity r k).1;omega⟩

theorem measure (r:Bool) (k:Fin 4) (d:Nat) (active:d<height r k.val) :
    Row.extent k (index r k d)=rowWidth r k.val (d+1) ∧
    ((index r k d).val=0 ↔ d+1=height r k.val) ∧
    (d+1=height r k.val → Row.extent k (index r k d)=1):=by
  have b:=(capacity r k).1
  have eq:Row.partialRow k (index r k d) ↔ k.val=3 ∧ d+1=1:=by
    unfold Row.partialRow index
    constructor
    · rintro ⟨top,high⟩;simp only [height,if_pos top] at high;exact ⟨top,by omega⟩
    · rintro ⟨top,first⟩;refine ⟨top,?_⟩;simp [height,top,first]
  have width:Row.extent k (index r k d)=rowWidth r k.val (d+1):=by
    by_cases cut:Row.partialRow k (index r k d)
    · simp only [Row.extent,rowWidth,if_pos cut,if_pos (eq.mp cut)]
    · simp only [Row.extent,rowWidth,if_neg cut,if_neg (fun x=>cut (eq.mpr x))];rfl
  refine ⟨width,by change height r k.val-(d+1)=0 ↔ _;omega,?_⟩
  intro full
  have no:¬(k.val=3 ∧ d+1=1):=by rintro ⟨top,one⟩;simp [height,top] at full;omega
  rw [width,rowWidth,if_neg no,full,Nat.sub_self];rfl

theorem setup {s:MachineState} (r:Bool) (k:Fin 4) (d tree:Nat) (active:d<height r k.val) (v:Mode s r k d tree) :
    Row.Entry s k (d+1) tree (index r k d):=
  ⟨v.toFixed,by rw [v.left];apply congrArg (BitVec.ofNat 64);change _=(height r k.val-(d+1))+1;omega,
     v.test,v.one,v.label,v.strideTag⟩

theorem moved {s:MachineState} (r:Bool) (k:Fin 4) (d tree:Nat)
    (v:Row.Carries s k (index r k d) ((d+1)+1) tree) : Mode s r k (d+1) tree :=
  ⟨v.toFixed,v.rem,v.test,v.one,v.msg,v.strideTag,v.stepTag⟩

def external (a:Word) := a.toNat<0x20000 ∨ 0x30000≤a.toNat
theorem external_free (p n:Nat) (small:p+n≤2048) (a:Word) (out:external a) : ¬Row.region p n a:=by
  rintro ⟨j,hj,b,e⟩
  rw [e] at out
  have lim:p+j<2048:=by omega
  have bs:=b.isLt
  have val:(Row.cursor p j b).toNat=0x20000+24*(p+j)+8*b.val:=by
    simp only [Row.cursor,arena,←BitVec.ofNat_add,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold external at out;rw [val] at out;omega

structure Snap (s t:MachineState) (r:Bool) (k:Fin 4) (d tree:Nat) (leaves:List LeafResult) (rows:Rows) (fee:ExecCost) : Prop where
  pc : t.pc=if d=height r k.val then 0x17e4#64 else 0x16b0#64
  control : Mode t r k d tree
  data : Ready t r k d rows
  shallow : Tail t k leaves
  keepLayer : t.getReg .x8=s.getReg .x8
  keepSelected : t.getReg .x26=s.getReg .x26
  root : d=height r k.val → rawAt t rootBuffer (rows d 0)
  mem (a:Word) (sc:scratchOutside a) (rb:∀j:Fin 4,a≠rootBuffer+BitVec.ofNat 64 (8*j.val)) (ext:external a) : t.getMem a=s.getMem a
  time : fee.cycles≤300000*d

#check measure
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end
