import ShrincsGolfCandidate.Caps2833.WireBucketLane
import ShrincsGolfCandidate.Caps2833.WirePackTables
import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke
import ShrincsGolfCandidate.Caps2833.WirePackReady

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Fixed (r : Bool) (m : Material) (sp : Nat) (t : MachineState) : Prop where
  stack : t.getReg .x2=w sp
  qHighBase : t.getReg .x5=w (0xffc4f4+16*routeN r)
  countRank : t.getReg .x6=w (Simplex.encode4 (coarse r m))
  fourth : t.getReg .x7=4#64
  bitBase : t.getReg .x10=19264#64
  bucketBase : t.getReg .x11=w (0xffc554+16*routeN r)
  quotBase : t.getReg .x13=0x11ba0#64
  rem3 : t.getReg .x14=w (m.counters 3%bucket r 3)
  rem2 : t.getReg .x15=w (m.counters 2%bucket r 2)
  rem1 : t.getReg .x16=w (m.counters 1%bucket r 1)
  rem0 : t.getReg .x17=w (m.counters 0%bucket r 0)
  eight : t.getReg .x18=8#64
  ones : t.getReg .x19=0xffffffffffffffff#64
  radix : t.getReg .x20=36079#64
  bank : t.getReg .x28=cell (sp+32) 0
  high : t.getReg .x31=w (sp+148)

private theorem third_ex (s : MachineState) (p:s.pc=0x2ab8#64) (recip:s.getReg .x15=reciprocal) :
    let v:=s.getReg .x30+s.getReg .x16
    ∃t, Steps signImage s 19 31 t ∧ t.pc=0x2b04#64 ∧ t.getReg .x30=guard v 0xfffffffffffffffc#64 ∧
      t.getReg .x8=choose4 v ∧ RegsPreserved thirdChanges s t ∧ ∀q,t.getMem q=s.getMem q :=
  ⟨_,third s p recip⟩

private theorem sew (n : Nat) (small : n<2^31) : (BitVec.ofNat 32 n).signExtend 64=w n := by
  have H : (BitVec.ofNat 32 n).msb=false := by simp [BitVec.msb_eq_decide,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false H]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,w];omega

theorem start (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (mask : Mask)
    (bounds : GoodSp sp) (valid : Valid r m) (entry : SaltEnd r sp m mask s) :
    ∃t,Steps signImage s 71 95 t ∧ t.pc=0x2b70#64 ∧ Fixed r m sp t ∧
      t.getReg .x12=0#64 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      ∀q,t.getMem q=s.getMem q := by
  let c (j : Fin 4):=m.counters j/bucket r j.val
  have sum : c 0+c 1+c 2+c 3≤182:=valid.2.2.2
  obtain ⟨_,limit,al⟩:=bounds
  have stackAccess (n : Nat) (hn:n≤148) (ha:n%4=0) :
       accessValid (s.getReg .x2+w n) 4=true := by
    rw [entry.stack,←BitVec.ofNat_add];simp [accessValid,rangeValid,MEMORY_BYTES];omega
  have getCo (i : Fin 4) : (s.getWord32 (s.getReg .x2+w (132+4*i.val))).signExtend 64=w (c i) := by
    rw [entry.stack,←BitVec.ofNat_add,show sp+(132+4*i.val)=sp+132+4*i.val by omega]
    change (s.getWord32 (qAddr sp 132 i)).signExtend 64=_
    rw [(entry.counters i i.isLt).1]
    exact sew _ (by have := (counter_bounds valid i).1;omega)
  have getRem (i : Fin 4) : readRem s (116+4*i.val)=w (m.counters i%bucket r i.val) := by
    unfold readRem;rw [entry.stack,←BitVec.ofNat_add,show sp+(116+4*i.val)=sp+116+4*i.val by omega]
    change (s.getWord32 (qAddr sp 116 i)).zeroExtend 64=_
    rw [(entry.counters i i.isLt).2]
    exact Push.extend32 _ ((Nat.mod_le _ _).trans_lt (counter_bounds valid i).2.1)
  obtain ⟨a,A,pa,s1,f1,d1,load2,ra,ma⟩:=first s entry.pc (stackAccess 140 (by decide) (by decide))
  obtain ⟨b,B,pb,s2,f2,d2,load3,recip,rb,mb⟩:=second a pa (by rw [ra .x2 (by decide)];exact stackAccess 144 (by decide) (by decide))
  obtain ⟨c',C,pc,f3,d3,rc,mc⟩:=third_ex b pb recip
  have partialRegs : RegsPreserved [.x7,.x8,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31] s c' :=
    (ra.trans (c:=[.x7,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]) rb (by decide) (by decide)).trans rc (by decide) (by decide)
  have memory : ∀q,c'.getMem q=s.getMem q:=fun q=>(mc q).trans ((mb q).trans (ma q))
  obtain ⟨t,D,pt,R,Q,four,rem3,rem2,rem1,rem0,bank,high,eight,ones,radix,rd,md⟩:=setup c' pc
    (by intro j;rw [partialRegs .x2 (by decide)];exact stackAccess _ (by have := j.isLt;omega) (by omega))
  have reg : RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x28,.x29,.x30,.x31] s t :=
    partialRegs.trans rd (by decide) (by decide)
  have stable (n : Nat) : readRem c' n=readRem s n := by
    unfold readRem;rw [partialRegs .x2 (by decide),getWord32_congr _ _ memory]
  have addrev (i j : Nat) : w i+w j=w (j+i) := by rw [←BitVec.ofNat_add,Nat.add_comm]
  have add1 : s.getReg .x16+s.getReg .x6=w (c 0+c 1) := by rw [entry.first,entry.second];exact addrev _ _
  have s1v : a.getReg .x16=w (c 0+c 1):=s1.trans add1
  have co2 : (s.getWord32 (s.getReg .x2+140#64)).signExtend 64=w (c 2):=getCo 2
  have co3 : (s.getWord32 (s.getReg .x2+144#64)).signExtend 64=w (c 3):=getCo 3
  have s2v : a.getReg .x17+a.getReg .x16=w (c 0+c 1+c 2) := by rw [load2,co2,s1v];exact addrev _ _
  have s3v : b.getReg .x30+b.getReg .x16=w (c 0+c 1+c 2+c 3) := by
    rw [load3,ra .x2 (by decide),getWord32_congr _ _ ma,co3,s2,s2v];exact addrev _ _
  have rankEq : t.getReg .x6=w (Simplex.encode4 (coarse r m)) := by
    rw [R,f3,d3,s3v,rc .x29 (by decide),rc .x31 (by decide),f2,d2,s2v,rc .x7 (by decide),
      rb .x7 (by decide),rc .x28 (by decide),rb .x28 (by decide),f1,d1,add1,partialRegs .x6 (by decide),entry.first]
    exact assemble _ _ _ _ sum
  refine ⟨t,((A.trans B).trans C).trans D,pt,?_,(reg _ (by decide)).trans entry.zero,reg _ (by decide),
    reg _ (by decide),fun q=>(md q).trans (memory q)⟩
  constructor
  · exact (reg _ (by decide)).trans entry.stack
  · rw [Q,partialRegs .x5 (by decide),entry.routeOff,←BitVec.ofNat_add,Nat.add_comm]
  · exact rankEq
  · exact four
  · exact (reg _ (by decide)).trans entry.quotaBitBase
  · exact (reg _ (by decide)).trans entry.tableBase
  · exact (reg _ (by decide)).trans entry.quotBase
  · exact rem3.trans ((stable 128).trans (getRem 3))
  · exact rem2.trans ((stable 124).trans (getRem 2))
  · exact rem1.trans ((stable 120).trans (getRem 1))
  · exact rem0.trans ((stable 116).trans (getRem 0))
  · exact eight
  · exact ones
  · exact radix
  · rw [bank,partialRegs .x2 (by decide),entry.stack];change w sp+w 36=w (sp+32+4*(0+1));rw [←BitVec.ofNat_add]
  · rw [high,partialRegs .x2 (by decide),entry.stack];exact (BitVec.ofNat_add ..).symm
#print axioms start
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def ba (r : Bool) (i : Fin 4) := W (0xffc554+16*routeN r+4*i.val)
def qa (r : Bool) (i : Fin 4) := W (0xffc4f4+16*routeN r+4*i.val)
def ma (i : Fin 4) := W (0x11bac+16*(3-i.val))

structure Inputs (b : Nat) (r : Bool) (m : Material) (s : MachineState) : Prop where
  high : highs b m s
  bucketWord : ∀ i,s.getWord32 (ba r i)=.ofNat 32 (bucket r i.val)
  qRadixWord : ∀ i,s.getWord32 (qa r i)=.ofNat 32 (qHigh r i.val)
  qWord : ∀ i,s.getWord32 (ma i)=.ofNat 32 (m.quotients i/quotientBase)

private theorem q_loc : ∀ i : Fin 4, alignToDword (ma i)=W (0x11000+2984+16*(3-i.val)) ∧ byteOffset (ma i)=4 := by decide +kernel
private theorem table_loc : ∀r : Bool, ∀i : Fin 4,
    ba r i=W (0xffc554+4*counterIndex r i) ∧ qa r i=W (0xffc4f4+4*counterIndex r i) := by decide +kernel

theorem sources (r : Bool) (m : Material) (sp : Nat) (s : MachineState)
    (rom : constantsAt signImage s) (data : outputAt s r m) (high : ∀j<173,s.getWord32 (highSlot sp j)=.ofNat 32 (hi m j)) :
    Inputs (sp+32) r m s := by
  constructor
  · intro j hj;change s.getWord32 (W (sp+32+116+4*j))=_
    rw [show sp+32+116+4*j=sp+148+4*j by omega];exact high j hj
  · intro i;rw [(table_loc r i).1];exact (pack_tables rom r i).1
  · intro i;rw [(table_loc r i).2];exact (pack_tables rom r i).2
  · intro i;obtain ⟨_,q,_⟩:=data.2 i
    change s.getMem (W (0x11000+2984+16*(3-i.val)))=W (m.quotients i/2^64) at q
    unfold MachineState.getWord32
    rw [(q_loc i).1,(q_loc i).2,q]
    apply BitVec.eq_of_toNat_eq
    simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,W,quotientBase]
    omega

def workRanges (b : Nat) : List (Nat×Nat) := [(b,b+88),(80,2920)]

theorem widen_stack {s t : MachineState} {b : Nat} (f : MemEqOutside (stackFrame b) s t) :
    MemEqOutside (workRanges b) s t := by
  intro q h;apply f;intro rng hr;rcases List.mem_singleton.mp hr with rfl;exact h _ (by simp [workRanges])

theorem widen_wire {s t : MachineState} {b : Nat} (f : MemEqOutside [(80,2920)] s t) :
    MemEqOutside (workRanges b) s t := fun q h=>f q (fun rng hr=>h rng (List.mem_cons_of_mem _ hr))

theorem sources_keep {s t : MachineState} {b : Nat} {r : Bool} {m : Material} (lo : 0xbff000≤b) (room : b<0xf00000)
    (source : Inputs b r m s) (f : MemEqOutside (workRanges b) s t) : Inputs b r m t := by
  have keep (a : Word) (far : (alignToDword a).toNat<b ∨ b+88≤(alignToDword a).toNat) (wire : 2920≤(alignToDword a).toNat) :
      t.getWord32 a=s.getWord32 a := by
    unfold MachineState.getWord32;rw [f];intro rng hr
    simp only [workRanges,List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl|rfl;exact far;exact Or.inr wire
  have loc : ∀r : Bool,∀i : Fin 4,0xf00100≤(alignToDword (ba r i)).toNat ∧ 0xf00100≤(alignToDword (qa r i)).toNat ∧
        2920≤(alignToDword (ma i)).toNat ∧ (alignToDword (ma i)).toNat<0x12000 := by decide +kernel
  constructor
  · intro j hj
    have addr : (highAddr b j).toNat=b+116+4*j:=by simp only [highAddr,W,BitVec.toNat_ofNat];omega
    exact (keep _ (Or.inr (by rw [alignToDword_toNat,addr];omega)) (by rw [alignToDword_toNat,addr];omega)).trans (source.high j hj)
  · intro i;have h:=(loc r i).1;exact (keep _ (Or.inr (by omega)) (by omega)).trans (source.bucketWord i)
  · intro i;have h:=(loc r i).2.1;exact (keep _ (Or.inr (by omega)) (by omega)).trans (source.qRadixWord i)
  · intro i;have h:=(loc r i).2.2;exact (keep _ (Or.inl (by omega)) h.1).trans (source.qWord i)
#print axioms sources
#print axioms sources_keep
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000

def allChanges : List Reg := [.x1,.x8,.x9,.x12,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x29,.x30]
def tailChanges : List Reg := [.x21,.x22,.x23,.x24,.x25,.x29]

theorem fixed_keep {r : Bool} {m : Material} {sp : Nat} {s t : MachineState}
    (f : SimplexRank.Fixed r m sp s) (reg : RegsPreserved allChanges s t) : SimplexRank.Fixed r m sp t :=
  ⟨(reg .x2 (by decide)).trans f.stack,
   (reg .x5 (by decide)).trans f.qHighBase,
   (reg .x6 (by decide)).trans f.countRank,
   (reg .x7 (by decide)).trans f.fourth,
   (reg .x10 (by decide)).trans f.bitBase,
   (reg .x11 (by decide)).trans f.bucketBase,
   (reg .x13 (by decide)).trans f.quotBase,
   (reg .x14 (by decide)).trans f.rem3,
   (reg .x15 (by decide)).trans f.rem2,
   (reg .x16 (by decide)).trans f.rem1,
   (reg .x17 (by decide)).trans f.rem0,
   (reg .x18 (by decide)).trans f.eight,
   (reg .x19 (by decide)).trans f.ones,
   (reg .x20 (by decide)).trans f.radix,
   (reg .x28 (by decide)).trans f.bank,
   (reg .x31 (by decide)).trans f.high⟩

theorem all_setups (i : Fin 7) : CallSetup i := by
  fin_cases i
  · exact call1
  · exact call2
  · exact call3
  · exact call4
  · exact call5
  · exact call6
  · exact call7

theorem radix_lt : ∀r : Bool, ∀j : Fin 38, tailRad r j.val<2^32 := by decide +kernel


def ArgumentRule (i : Fin 7) : Prop := ∀ (r : Bool) (m : Material) (v : Valid r m) (sp : Nat) (s : MachineState),
  SimplexRank.Fixed r m sp s → Inputs (sp+32) r m s →
  supplied s i=W (digitAt r m 4 (35-i.val)) ∧ accessValid (quotientAddr s i) 4=true ∧
  accessValid (radixAddr s i) 4=true ∧ (s.getWord32 (radixAddr s i)).zeroExtend 64=W (baseAt r 4 (35-i.val))

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem qaddr0 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 0=W 72620 := by
  unfold quotientAddr;rw [f.quotBase];rfl
private theorem raddr0 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 0=ba r 2 := by
  change s.getReg .x11+W 8=_;rw [f.bucketBase,←BitVec.ofNat_add];rfl
private theorem safeQ0 : accessValid (W 72620) 4=true := by decide +kernel
private theorem safeR0 : ∀u : Bool,accessValid (ba u 2) 4=true := by decide +kernel
private theorem digit0 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 0=W (digitAt r m 4 35) := by
  exact f.rem2
private theorem radix0 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 0)).zeroExtend 64=W (baseAt r 4 35) := by
  rw [raddr0 r m sp s f,src.bucketWord];exact extend32 _ (radix_lt r 35)
theorem args0 : ArgumentRule 0 := by
  intro r m v sp s f src
  exact ⟨digit0 r m sp s v f src,(qaddr0 r m sp s f) ▸ safeQ0,(raddr0 r m sp s f) ▸ safeR0 r,radix0 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem qaddr1 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 1=W 72620 := by
  unfold quotientAddr;rw [f.quotBase];rfl
private theorem raddr1 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 1=ba r 1 := by
  change s.getReg .x11+W 4=_;rw [f.bucketBase,←BitVec.ofNat_add];rfl
private theorem safeQ1 : accessValid (W 72620) 4=true := by decide +kernel
private theorem safeR1 : ∀u : Bool,accessValid (ba u 1) 4=true := by decide +kernel
private theorem digit1 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 1=W (digitAt r m 4 34) := by
  exact f.rem1
private theorem radix1 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 1)).zeroExtend 64=W (baseAt r 4 34) := by
  rw [raddr1 r m sp s f,src.bucketWord];exact extend32 _ (radix_lt r 34)
theorem args1 : ArgumentRule 1 := by
  intro r m v sp s f src
  exact ⟨digit1 r m sp s v f src,(qaddr1 r m sp s f) ▸ safeQ1,(raddr1 r m sp s f) ▸ safeR1 r,radix1 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem qaddr2 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 2=W 72620 := by
  unfold quotientAddr;rw [f.quotBase];rfl
private theorem raddr2 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 2=ba r 0 := by
  change s.getReg .x11+W 0=_;rw [f.bucketBase,←BitVec.ofNat_add];rfl
private theorem safeQ2 : accessValid (W 72620) 4=true := by decide +kernel
private theorem safeR2 : ∀u : Bool,accessValid (ba u 0) 4=true := by decide +kernel
private theorem digit2 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 2=W (digitAt r m 4 33) := by
  exact f.rem0
private theorem radix2 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 2)).zeroExtend 64=W (baseAt r 4 33) := by
  rw [raddr2 r m sp s f,src.bucketWord];exact extend32 _ (radix_lt r 33)
theorem args2 : ArgumentRule 2 := by
  intro r m v sp s f src
  exact ⟨digit2 r m sp s v f src,(qaddr2 r m sp s f) ▸ safeQ2,(raddr2 r m sp s f) ▸ safeR2 r,radix2 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem qaddr3 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 3=W 72620 := by
  unfold quotientAddr;rw [f.quotBase];rfl
theorem raddr3 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 3=qa r 3 := by
  change s.getReg .x5+W 12=_;rw [f.qHighBase,←BitVec.ofNat_add];rfl
theorem safeQ3 : accessValid (W 72620) 4=true := by decide +kernel
theorem safeR3 : ∀u : Bool,accessValid (qa u 3) 4=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem qaddr4 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 4=W 72636 := by
  unfold quotientAddr;rw [f.quotBase];rfl
theorem raddr4 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 4=qa r 2 := by
  change s.getReg .x5+W 8=_;rw [f.qHighBase,←BitVec.ofNat_add];rfl
theorem safeQ4 : accessValid (W 72636) 4=true := by decide +kernel
theorem safeR4 : ∀u : Bool,accessValid (qa u 2) 4=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem qaddr5 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 5=W 72652 := by
  unfold quotientAddr;rw [f.quotBase];rfl
theorem raddr5 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 5=qa r 1 := by
  change s.getReg .x5+W 4=_;rw [f.qHighBase,←BitVec.ofNat_add];rfl
theorem safeQ5 : accessValid (W 72652) 4=true := by decide +kernel
theorem safeR5 : ∀u : Bool,accessValid (qa u 1) 4=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem qaddr6 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : quotientAddr s 6=W 72668 := by
  unfold quotientAddr;rw [f.quotBase];rfl
theorem raddr6 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) : radixAddr s 6=qa r 0 := by
  change s.getReg .x5+W 0=_;rw [f.qHighBase,←BitVec.ofNat_add];rfl
theorem safeQ6 : accessValid (W 72668) 4=true := by decide +kernel
theorem safeR6 : ∀u : Bool,accessValid (qa u 0) 4=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem quotient_small {r : Bool} {m : Material} (valid : Valid r m) (i : Fin 4) : m.quotients i/quotientBase<2^32 := by
  have cap : ∀u : Bool,∀j : Fin 4,qCap u j≤2^32*quotientBase := by decide +kernel
  exact (Nat.div_lt_iff_lt_mul (by decide : 0<quotientBase)).2 ((valid.2.1 i).trans_le (cap r i))

theorem lifted (s : MachineState) (a b : Word) (n : Nat) (eq : a=b) (read : s.getWord32 b=.ofNat 32 n)
   (small : n<2^32) : (s.getWord32 a).zeroExtend 64=W n :=
   (congrArg (fun z=>(s.getWord32 z).zeroExtend 64) eq).trans ((congrArg (BitVec.zeroExtend 64) read).trans (extend32 n small))
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem digit3 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 3=W (digitAt r m 4 32) := by
  exact lifted s (quotientAddr s 3) (ma 3) (m.quotients 3/quotientBase) (qaddr3 r m sp s f) (src.qWord 3) (quotient_small v 3)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem cap_3 : ∀u : Bool,qHigh u 3<2^32 := by decide +kernel
private theorem logical_3 (r : Bool) : baseAt r 4 32=qHigh r 3 := by
   simp only [baseAt,show (4:Fin 5).val=4 by rfl,if_true,tailRad,if_neg (by decide : ¬32<29),if_pos (by decide : 32<33)]
theorem radix3 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 3)).zeroExtend 64=W (baseAt r 4 32) := by
  exact (lifted s (radixAddr s 3) (qa r 3) (qHigh r 3) (raddr3 r m sp s f) (src.qRadixWord 3) (cap_3 r)).trans (congrArg W (logical_3 r).symm)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem args3 : ArgumentRule 3 := by
  intro r m v sp s f src
  exact ⟨digit3 r m sp s v f src,(qaddr3 r m sp s f) ▸ safeQ3,(raddr3 r m sp s f) ▸ safeR3 r,radix3 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end
