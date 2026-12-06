import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateShape
import ShrincsGolfCandidate.Caps2833.Signer.CaptureMemory
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateFrame
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitStore
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateDigit

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem capturing_digit (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552)
    (l lf tree:Nat) (k:Fin 23) (n v len : Nat) (w : CaptureWork s l lf tree k) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v)
    (out:s.getReg .x23=DigitStore.src) (max:s.getReg .x28=.ofNat 64 len)
    (xs:List Nat) (pr:LeafPrefix.State s xs len l lf tree) (index:xs.length=k.val) (active:k.val<len) :
    SimRun signImage s (chainProgram l tree lf k n 0 v) (56+30*n) (fun u ans z=>
      u.pc=(if k.val+1=len then 0x252c#64 else 0x2410#64) ∧ u.getReg .x30=.ofNat 64 (k.val+1) ∧
      LeafPrefix.State u (xs++[ans.last]) len l lf tree ∧ ans.last<Logical.ChainSize ∧
      (∀ r,r ∉ .x30::registerChanges→u.getReg r=s.getReg r) ∧
      (∀ a,Outside a→slots k a→¬region k 0 (n+1) a→u.getMem a=s.getMem a) ∧
      stored u k 0 ans.path ∧ ans.path.length=n+1 ∧ (∀x∈ans.path,x<Logical.ChainSize) ∧ z=⟨56+30*n,65+171*n,n,n⟩) := by
  have body:=captured_shape s pc i l lf tree k n v w src cap positive small bound value
  rw [show 56+30*n=36+30*n+20 by omega]
  apply body.then_steps_var (M:=20)
  rintro t ans fee ⟨here,node,size,frame,reg,mem,tape,tapeSize,ranges,rfl⟩ _
  have gr(q:Reg)(h:q∉registerChanges):t.getReg q=s.getReg q:=by
    have low:q∉clobbered:=by intro inside;apply h;cases q <;>first|decide|exact False.elim (by simpa [clobbered] using inside)
    exact (reg q low).trans (start_reg s q h)
  have gm := path_frame s t pc l lf tree k w i src n mem
  have out':t.getReg .x23=DigitStore.src:=(gr _ (by decide)).trans out
  have idx':t.getReg .x30=.ofNat 64 k.val:=(gr _ (by decide)).trans w.index
  have len':t.getReg .x28=.ofNat 64 len:=(gr _ (by decide)).trans max
  have prt:=prefix_transport pr (fun x hx high=>gm x hx (above k (n+1) (by omega) x high))
  have bits:=LeafPrefix.high_small xs pr.canonical
  rw [index] at bits
  have write:=DigitStore.words t frame.stack out' k idx' ans.last (LeafHash.high xs) node size prt.transposed bits
  have snoc:=prt.snoc (by omega) ans.last size (by dsimp only;simpa only [index] using write)
  obtain ⟨nextReg,branch⟩:=DigitStore.next t
  rw [idx',len'] at branch
  have plus:BitVec.ofNat 64 k.val+1=BitVec.ofNat 64 (k.val+1):= by rw [BitVec.ofNat_add];rfl
  have same:(BitVec.ofNat 64 (k.val+1)==BitVec.ofNat 64 len)=decide (k.val+1=len):=by
    have a:=k.isLt;have q:=pr.bounds.2
    by_cases h:k.val+1=len
    · simp [h]
    · have ne:BitVec.ofNat 64 (k.val+1)≠BitVec.ofNat 64 len:=by
        intro e;have eq:=congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at eq;omega
      rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false h]
  refine ⟨20,20,_,by decide,DigitStore.run t here frame.stack out' k idx',?_,?_,snoc,size,?_,?_,?_,tapeSize,ranges,?_⟩
  · simpa only [plus,same,decide_eq_true_eq] using branch
  · exact nextReg.trans (congrArg (·+1) idx' |>.trans plus)
  · intro r hr
    exact (saved_regs t r hr).trans (gr r (fun h=>hr (List.mem_cons_of_mem _ h)))
  · intro a ext neq miss
    rw [write,if_neg neq.1,if_neg neq.2.1,if_neg neq.2.2,gm a ext miss]
  · apply stored_congr k 0 ans.path (by omega) _ tape
    intro dep part
    let x:=location k dep part
    have low:x.toNat<Chain.sp.toNat:=(tap_span _ _ k.isLt dep.isLt part).2
    have exceptional (a:Word)(high:Chain.sp.toNat≤a.toNat):x≠a:=by rintro eq;rw [eq] at low;omega
    have within:∀q:Fin 23,Chain.sp.toNat≤(DigitStore.slot q 1).toNat ∧ Chain.sp.toNat≤(DigitStore.slot q 2).toNat:=by unfold DigitStore.slot;decide +kernel
    change (DigitStore.saved t).getMem x=t.getMem x
    rw [write,if_neg (exceptional _ (by decide)),if_neg (exceptional _ (within k).2),if_neg (exceptional _ (within k).1)]
  · simp [ExecCost.add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

#check capturing_digit
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def Cold (x:Word) : Prop := x.toNat<Chain.sp.toNat ∨ Chain.sp.toNat+512≤x.toNat

theorem cold (x:Word) (j:Fin 23) (c:Cold x) : Outside x ∧ slots j x := by
  have inside:∀j:Fin 23,¬Cold (DigitStore.slot j 1) ∧ ¬Cold (DigitStore.slot j 2):=by unfold Cold DigitStore.slot;decide +kernel
  have mid:¬Cold DigitStore.maskAddr:=by unfold Cold;decide
  constructor
  · rcases c with lo|hi
    · exact .inl (lt_of_lt_of_le lo (by decide))
    · exact .inr (le_trans (by decide) hi)
  · exact ⟨fun h=>mid (h ▸ c),fun h=>(inside j).2 (h ▸ c),fun h=>(inside j).1 (h ▸ c)⟩

structure Static (s:MachineState) (l lf tree origin len:Nat) (capBase:Word) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  noCapture : s.getReg .x19=0#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  seedOrigin : s.getReg .x29=.ofNat 64 origin
  base : s.getReg .x18=0x220000#64
  shift : s.getReg .x9=0x1800000000#64
  privateMode : s.getReg .x17=0#64
  out : s.getReg .x23=DigitStore.src
  lenReg : s.getReg .x28=.ofNat 64 len
  caps : s.getReg .x13=capBase

theorem Static.keep {s t:MachineState} {l lf tree origin len:Nat} {capBase:Word}
    (a:Static s l lf tree origin len capBase) (r:∀ r,r ∉ .x30::registerChanges→t.getReg r=s.getReg r) :
    Static t l lf tree origin len capBase := by
  constructor <;> first | exact (r _ (by decide)).trans a.stack | exact (r _ (by decide)).trans a.last |
    exact (r _ (by decide)).trans a.noCapture | exact (r _ (by decide)).trans a.radix | exact (r _ (by decide)).trans a.factor |
    exact (r _ (by decide)).trans a.stride | exact (r _ (by decide)).trans a.head | exact (r _ (by decide)).trans a.treeWord |
    exact (r _ (by decide)).trans a.seedOrigin | exact (r _ (by decide)).trans a.base | exact (r _ (by decide)).trans a.shift |
    exact (r _ (by decide)).trans a.privateMode | exact (r _ (by decide)).trans a.out | exact (r _ (by decide)).trans a.lenReg |
    exact (r _ (by decide)).trans a.caps

abbrev capAt (p:Word) (k:Nat) := p+BitVec.ofNat 64 (4*k)
structure Material (s:MachineState) (origin len:Nat) (capBase:Word) (lim seed:Nat→Nat) : Prop where
  room : origin+len≤23552
  widths(k:Nat)(hk:k<len) : 0<lim k ∧ lim k<70
  word(k:Nat)(hk:k<len) : (s.getWord32 (capAt capBase k)).zeroExtend 64=BitVec.ofNat 64 (lim k)
  span(k:Nat)(hk:k<len) : accessValid (capAt capBase k) 4=true ∧ Cold (alignToDword (capAt capBase k))
  valid(k:Nat)(hk:k<len) : seed k<Logical.ChainSize
  pool(k:Nat)(hk:k<len) : let p:=SeedLoad.addr (origin+k)
    (s.getMem p,s.getMem (p+8),s.getMem (p+16))=nodeOf (seed k)

theorem Material.keep {s t:MachineState} {o len:Nat} {p:Word} {lim seed:Nat→Nat} (m:Material s o len p lim seed)
    (f:∀x,Cold x→t.getMem x=s.getMem x) : Material t o len p lim seed := by
  refine ⟨m.room,m.widths,?_,m.span,m.valid,?_⟩
  · intro j hj;have same:t.getWord32 (capAt p j)=s.getWord32 (capAt p j):=by
      unfold MachineState.getWord32;rw [f _ (m.span j hj).2]
    rw [same];exact m.word j hj
  · intro k hk;dsimp only
    have H:=m.room
    have enough(i:Fin 3):Cold (SeedLoad.addr (o+k)+BitVec.ofNat 64 (8*i.val)):=by
      apply Or.inl
      have n:=i.isLt
      simp only [SeedLoad.addr,←BitVec.ofNat_add,BitVec.toNat_ofNat]
      change _ < 0xdffb30
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have zero:Cold (SeedLoad.addr (o+k)):=by simpa using enough 0
    rw [f _ zero,f _ (show Cold (SeedLoad.addr (o+k)+8) from enough 1),f _ (show Cold (SeedLoad.addr (o+k)+16) from enough 2)]
    exact m.pool k hk

theorem actualCap {s:MachineState} (idx:Nat) (p:Word) (r:s.getReg .x30=.ofNat 64 idx) (b:s.getReg .x13=p) :
    SeedLoad.capAddr s=capAt p idx := by
  rw [SeedLoad.capAddr,r,b];congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

#check Material.keep
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Capturing (s:MachineState) (l lf tree origin len:Nat) (capBase:Word) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  selected : s.getReg .x19=0xffffffffffffffff#64
  pathWidth : s.getReg .x15=1680#64
  nodeWidth : s.getReg .x20=24#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  seedOrigin : s.getReg .x29=.ofNat 64 origin
  base : s.getReg .x18=0x220000#64
  shift : s.getReg .x9=0x1800000000#64
  privateMode : s.getReg .x17=0#64
  out : s.getReg .x23=DigitStore.src
  lenReg : s.getReg .x28=.ofNat 64 len
  caps : s.getReg .x13=capBase

theorem Capturing.keep {s t:MachineState} {l lf tree origin len:Nat} {capBase:Word}
    (a:Capturing s l lf tree origin len capBase) (r:∀ r,r ∉ .x30::registerChanges→t.getReg r=s.getReg r) :
    Capturing t l lf tree origin len capBase := by
  constructor <;> first | exact (r _ (by decide)).trans a.stack | exact (r _ (by decide)).trans a.last |
    exact (r _ (by decide)).trans a.selected | exact (r _ (by decide)).trans a.pathWidth | exact (r _ (by decide)).trans a.nodeWidth | exact (r _ (by decide)).trans a.radix | exact (r _ (by decide)).trans a.factor |
    exact (r _ (by decide)).trans a.stride | exact (r _ (by decide)).trans a.head | exact (r _ (by decide)).trans a.treeWord |
    exact (r _ (by decide)).trans a.seedOrigin | exact (r _ (by decide)).trans a.base | exact (r _ (by decide)).trans a.shift |
    exact (r _ (by decide)).trans a.privateMode | exact (r _ (by decide)).trans a.out | exact (r _ (by decide)).trans a.lenReg |
    exact (r _ (by decide)).trans a.caps

private theorem cell_nat (ch:Fin 23)(i:Fin 70)(k:Fin 3) : (location ch i k).toNat=196608+24*(70*ch.val+i.val)+8*k.val:=by
  simp only [location,tap,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have a:=ch.isLt;have b:=i.isLt;have c:=k.isLt;omega)

theorem region_low {ch:Fin 23} {n:Nat} (bound:n≤70) {x:Word} (inPath:region ch 0 n x) :
    0x30000≤x.toNat ∧ x.toNat<0x40000:=by
  obtain ⟨i,hi,k,rfl⟩:=inPath
  have v:=ch.isLt
  have off:=k.isLt
  rw [Nat.zero_add,cell_nat ch ⟨i,by omega⟩ k]
  omega

theorem distinct_paths {a b:Fin 23} (different:a≠b) {n:Nat} (small:n≤70) (j:Fin 70) (k:Fin 3) :
    ¬region a 0 n (location b j k):=by
  rintro ⟨i,hi,m,eq⟩
  have val:=congrArg BitVec.toNat eq
  have aa:=a.isLt;have bb:=b.isLt;have jj:=j.isLt;have kk:=k.isLt;have mm:=m.isLt
  rw [Nat.zero_add,cell_nat b j k,cell_nat a ⟨i,by omega⟩ m] at val
  apply different;apply Fin.ext;change _ = _ at val;omega

def captureCold (x:Word) := Cold x ∧ (x.toNat<0x30000 ∨ 0x40000≤x.toNat)

theorem Material.capture_keep {s t:MachineState} {o len:Nat} {p:Word} {lim seed:Nat→Nat} (m:Material s o len p lim seed)
    (readonly:∀j,j<len→0x40000≤(alignToDword (capAt p j)).toNat)
    (f:∀x,captureCold x→t.getMem x=s.getMem x) : Material t o len p lim seed :=by
  refine ⟨m.room,m.widths,?_,m.span,m.valid,?_⟩
  · intro j hj
    have mem:t.getWord32 (capAt p j)=s.getWord32 (capAt p j):=by
      unfold MachineState.getWord32;rw [f _ ⟨(m.span j hj).2,Or.inr (readonly j hj)⟩]
    rw [mem];exact m.word j hj
  · intro j hj;dsimp only
    have limit:=m.room
    have good (i:Fin 3):captureCold (SeedLoad.addr (o+j)+BitVec.ofNat 64 (8*i.val)):=by
      have off:=i.isLt
      have bv:(SeedLoad.addr (o+j)+BitVec.ofNat 64 (8*i.val)).toNat = 0x220000+24*(o+j)+8*i.val:=by
        simp only [SeedLoad.addr,←BitVec.ofNat_add,BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨Or.inl (by rw [bv];change _ < 0xdffb30;omega),Or.inr (by rw [bv];omega)⟩
    have a:captureCold (SeedLoad.addr (o+j)):=by simpa using good 0
    rw [f _ a,f _ (show captureCold (SeedLoad.addr (o+j)+8) from good 1),f _ (show captureCold (SeedLoad.addr (o+j)+16) from good 2)];exact m.pool j hj

#check distinct_paths
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block OracleComp OracleSpec Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def records (s:MachineState) (lim:Nat→Nat) : Nat→List ChainResult→Prop
  | _,[]=>True
  | j,x::xs=>x.path.length=lim j+1 ∧ stored s j 0 x.path ∧ (∀v∈x.path,v<ChainSize) ∧ records s lim (j+1) xs

private theorem cell_limits (ch:Fin 23) (d:Fin 70) (part:Fin 3) (any:Fin 23) :
    Outside (location ch d part) ∧ slots any (location ch d part):=by
  let x:=location ch d part
  have within:x.toNat<Chain.sp.toNat:=(tap_span _ _ ch.isLt d.isLt part).2
  have ex:Outside x:=Or.inl (lt_of_lt_of_le within (by decide))
  have slot(x':Word)(hi:Chain.sp.toNat≤x'.toNat):x≠x':=by intro eq;rw [eq] at within;omega
  have up:∀j:Fin 23,Chain.sp.toNat≤(DigitStore.slot j 1).toNat ∧ Chain.sp.toNat≤(DigitStore.slot j 2).toNat:=by unfold DigitStore.slot;decide +kernel
  exact ⟨ex,slot _ (by decide),slot _ (up any).2,slot _ (up any).1⟩

structure CapturedDone (s t:MachineState) (l lf tree origin len:Nat) (p:Word)
    (lim:Nat→Nat) (xs:List Nat) (ys:List ChainResult) (k n:Nat) (fee:ExecCost) : Prop where
  endAt : t.pc=0x252c#64
  control : Capturing t l lf tree origin len p
  full : LeafPrefix.State t (xs++ys.map ChainResult.last) len l lf tree
  leaves : ys.length=n
  regs (r:Reg)(h:r ∉ .x30::registerChanges): t.getReg r=s.getReg r
  recorded : records t lim k ys
  earlier (i:Fin 23) (low:i.val<k) (d:Fin 70) (a:Fin 3) : t.getMem (location i d a)=s.getMem (location i d a)
  mem (a:Word)(h:captureCold a): t.getMem a=s.getMem a
  time : fee.cycles≤12000*n

theorem capture_batch (s:MachineState) (l lf tree origin len:Nat) (capBase:Word) (lim seed:Nat→Nat)
    (st:Capturing s l lf tree origin len capBase) (data:Material s origin len capBase lim seed)
    (readonly:∀j,j<len→0x40000≤(alignToDword (capAt capBase j)).toNat)
    (xs:List Nat) (k n:Nat) (ix:xs.length=k) (total:k+n=len)
    (pc:s.pc=if n=0 then 0x252c#64 else 0x2410#64) (reg:s.getReg .x30=.ofNat 64 k)
    (initialPart:LeafPrefix.State s xs len l lf tree) :
    SimRun signImage s (batch (fun j=>chainProgram l tree lf j (lim j) 0 (seed j)) n k)
      (2200*n) (fun t ys fee=>CapturedDone s t l lf tree origin len capBase lim xs ys k n fee) := by
  induction n generalizing s xs k with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List ChainResult) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u ys z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,st,by simpa using initialPart,rfl,fun _ _=>rfl,trivial,fun _ _ _ _=>rfl,fun _ _=>rfl,by decide⟩
  | succ n ih=>
    have limN:=initialPart.bounds.2
    let j:Fin 23:=⟨k,by omega⟩
    let ptr:Fin 23552:=⟨origin+k,by have :=data.room;omega⟩
    have act:k<len:=by omega
    have ctr:CaptureWork s l lf tree k:=⟨st.stack,st.last,st.selected,st.pathWidth,st.nodeWidth,st.radix,st.factor,st.stride,st.head,st.treeWord,reg⟩
    have address:=actualCap k capBase reg st.caps
    have src:SeedLoad.Source s ptr:=⟨st.privateMode,st.base,st.shift,by rw [st.seedOrigin,reg,←BitVec.ofNat_add],by rw [address];exact (data.span k act).1⟩
    have ca:(s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 (lim k):=by rw [address];exact data.word k act
    have small:=data.widths k act
    have first:=capturing_digit s (by simpa using pc) ptr l lf tree j (lim k) (seed k) len ctr src ca small.1 small.2
      (data.valid k act) (data.pool k act) st.out st.lenReg xs initialPart ix act
    let cont (v:ChainResult) : OracleComp HashSpec (List ChainResult) := do
      let tail ← batch (fun j=>chainProgram l tree lf j (lim j) 0 (seed j)) n (k+1)
      pure (v::tail)
    have comb:=first.bind (m₂:=2200*n) (ideal₂:=cont)
      (P₂:=fun t v _ u ys fee=>∃tail,ys=v::tail ∧ CapturedDone t u l lf tree origin len capBase lim (xs++[v.last]) tail (k+1) n fee)
      (fun t v z h _=>by
        obtain ⟨atPC,index,prefixT,_,regs,wrote,_,_,_,_⟩:=h
        have keep(a:Word)(q:captureCold a):t.getMem a=s.getMem a:=by
          apply wrote a (cold a j q.1).1 (cold a j q.1).2
          intro h;obtain ⟨lo,hi⟩:=region_low (by omega : lim k+1≤70) h;rcases q.2 with low|high <;>omega
        have cond:(j.val+1=len) ↔ n=0:=by dsimp[j];omega
        have loc:t.pc=(if n=0 then 0x252c#64 else 0x2410#64):=by
          by_cases done:n=0
          · simpa only [if_pos done,if_pos (cond.mpr done)] using atPC
          · simpa only [if_neg done,if_neg (fun eq=>done (cond.mp eq))] using atPC
        have rest:=ih t (st.keep regs) (data.capture_keep readonly keep) (xs++[v.last]) (k+1) (by simp [ix]) (by omega) loc index prefixT
        have mapped:=rest.map (v::·)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨t,pr,rfl⟩ _;exact ⟨t,rfl,pr⟩)
    rw [batch]
    apply comb.conseq (by omega)
    rintro t ys z ⟨u,v,c1,c2,⟨_,_,_,_,regs,wrote,storedV,lenV,rangeV,rfl⟩,_,⟨tail,rfl,h⟩,_,rfl⟩ _
    refine ⟨h.endAt,h.control,?_,by simp [h.leaves],fun r nr=>(h.regs r nr).trans (regs r nr),?_,?_,?_,?_⟩
    · simpa only [List.map_cons,List.append_assoc,List.singleton_append] using h.full
    · refine ⟨lenV,?_,rangeV,h.recorded⟩
      exact stored_congr j 0 v.path (by omega) (fun d part=>h.earlier j (by dsimp[j];omega) d part) storedV
    · intro old low dig part
      obtain ⟨ext,other⟩:=cell_limits old dig part j
      have ne:j≠old:=by intro eq;have ex:=congrArg Fin.val eq;dsimp [j] at ex;omega
      exact (h.earlier old (by omega) dig part).trans (wrote _ ext other (distinct_paths ne (by omega) dig part))
    · intro a q
      apply (h.mem a q).trans (wrote a (cold a j q.1).1 (cold a j q.1).2 ?_)
      intro inside;obtain ⟨lo,hi⟩:=region_low (by omega : lim k+1≤70) inside;rcases q.2 with low|high <;>omega
    · have tailBill:=h.time;change 65+171*lim k+c2.cycles≤12000*(n+1);omega

#check capture_batch
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end
