import ShrincsGolfCandidate.Caps2833.Verify.CarryTables
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.DigitStable
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem locate : ∀r l,
  let lay := BitVec.ofNat 64 l.val ||| (if r then 4#64 else 0#64)
  0xffc5f8#64+(lay <<< 4)=limitAddr r l ∧
  accessValid (limitAddr r l) 8=true ∧ accessValid (limitAddr r l+8#64) 8=true ∧
  limitAddr r l+8#64=address (layerLimit_offset+16*layer r l+8) := by
  intro r l;cases r <;> fin_cases l <;> decide +kernel

def untouched (k:Reg) : Prop := k≠.x10 ∧ k≠.x13 ∧ k≠.x14 ∧ k≠.x15
structure SavedAcross (s t:MachineState) (r:Bool) (l:Fin 4) : Prop where
  memory : ∀a,t.getMem a=s.getMem a
  layerId : t.getReg .x10=.ofNat 64 (layer r l)
  layerOff : t.getReg .x14=.ofNat 64 (16*layer r l)
  accumulator : t.pc=0x16c4#64 → t.getReg .x13=0#64
  registers : ∀ k,untouched k → t.getReg k=s.getReg k

theorem SavedAcross.through16b8 {s t:MachineState} {r:Bool} {l:Fin 4} (saved:SavedAcross s t r l) :
    SavedAcross s (b16b8 t) r l := by
  have zero : (b16b8 t).pc=0x16c4#64 → (b16b8 t).getReg .x13=0#64:=by
    intro pc
    have dest:(b16b8 t).pc=(if !((b16b8 t).getReg .x13==0#64) then 0x1a2c#64 else 0x16c4#64):=rfl
    by_contra nz
    have test:((b16b8 t).getReg .x13==0#64)=false:=
      Bool.eq_false_iff.mpr (fun e=>nz (eq_of_beq e))
    rw [dest,test] at pc
    contradiction
  refine ⟨saved.memory,saved.layerId,saved.layerOff,zero,?_⟩
  intro k hk
  exact Eq.trans (by cases k <;>simp [untouched] at hk <;>rfl) (saved.registers k hk)

theorem SavedAcross.through16ac {s t:MachineState} {r:Bool} {l:Fin 4} (saved:SavedAcross s t r l) :
    SavedAcross s (b16ac t) r l := by
  have zero : (b16ac t).pc=0x16c4#64 → (b16ac t).getReg .x13=0#64:=by
    intro pc
    have dest:(b16ac t).pc=(if (b16ac t).getReg .x13==0#64 then 0x16c4#64 else 0x16b4#64):=rfl
    by_contra nz
    have test:((b16ac t).getReg .x13==0#64)=false:=
      Bool.eq_false_iff.mpr (fun e=>nz (eq_of_beq e))
    rw [dest,test] at pc
    contradiction
  refine ⟨saved.memory,saved.layerId,saved.layerOff,zero,?_⟩
  intro k hk
  exact Eq.trans (by cases k <;>simp [untouched] at hk <;>rfl) (saved.registers k hk)

theorem SavedAcross.through16b4 {s t:MachineState} {r:Bool} {l:Fin 4} (saved:SavedAcross s t r l) :
    SavedAcross s (b16b4 t) r l := by
  have zero : (b16b4 t).pc=0x16c4#64 → (b16b4 t).getReg .x13=0#64:=by
    intro h;change 0x1a2c#64=0x16c4#64 at h;contradiction
  refine ⟨saved.memory,saved.layerId,saved.layerOff,zero,?_⟩
  intro k hk
  exact Eq.trans (by cases k <;>simp [untouched] at hk <;>rfl) (saved.registers k hk)

theorem compare_framed (s : MachineState) (pc:s.pc=0x168c#64) {r : Bool} {l : Fin 4}
    (i : Layout s r l) :
    ∃ (n : Nat) (t : MachineState), n≤11 ∧ Steps verifyImage s n n t ∧
      t.pc=(if pairNat (s.getReg .x11) (s.getReg .x12)≤(params r l.val).words*(params r l.val).divisor
        then 0x16c4#64 else 0x1a2c#64) ∧ SavedAcross s t r l := by
  let addr:=limitAddr r l
  let u:=b168c s
  obtain ⟨equalAddr,v0,v1,_⟩:=locate r l
  have access:0xffc5f8#64+((s.getReg .x30|||s.getMem (s.getReg .x2+32#64)) <<< 4)=addr:=by
    rw [i.stack,i.route,i.row,equalAddr]
  have spWord:s.getMem (s.getReg .x2+32#64)=(if r then 4#64 else 0#64):=by rw [i.stack,i.route]
  have first:=b168c_steps s pc (by
    simp only [Result.obligs,b168cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    fin_cases l <;> cases r <;> decide +kernel)
  have read:u.getReg .x15=s.getMem (addr+8#64):=by
    simp only [u,b168c,Result.toState_getReg,b168cSym.res,RegFile.get,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    apply congrArg s.getMem
    fin_cases l <;> cases r <;>rfl
  have ptr:u.getReg .x13=addr:=by
    simp only [u,b168c,Result.toState_getReg,b168cSym.res,RegFile.get,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    fin_cases l <;> cases r <;>rfl
  have layerId : u.getReg .x10=.ofNat 64 (layer r l) := by
    change s.getReg .x30|||s.getMem (s.getReg .x2+32#64)=_
    rw [i.row,spWord]
    cases r <;>fin_cases l <;>rfl
  have layerOff:u.getReg .x14=.ofNat 64 (16*layer r l):=by
    change u.getReg .x10<<<4=_
    rw [layerId];cases r <;>fin_cases l <;>rfl
  have one:SavedAcross s u r l := by
    refine ⟨fun _=>rfl,layerId,layerOff,?_,?_⟩
    · intro h
      change ((if (s.getReg .x12)==u.getReg .x15 then 0x16b8#64 else 0x16ac#64):Word)=0x16c4#64 at h
      split at h <;>contradiction
    intro k safe
    cases k <;>simp [untouched] at safe <;>rfl
  have whereAt:u.pc=(if s.getReg .x12==s.getMem (addr+8#64) then 0x16b8#64 else 0x16ac#64):=by
    change (if s.getReg .x12==u.getReg .x15 then _ else _)=_
    rw [read];rfl
  have target:=limit_value s i.readonly r l
  rw [←target]
  have gt:=pair_lt (s.getMem addr) (s.getMem (addr+8#64)) (s.getReg .x11) (s.getReg .x12)
  by_cases eq:s.getReg .x12=s.getMem (addr+8#64)
  · have go:u.pc=0x16b8#64:=by simpa [eq] using whereAt
    have va:accessValid addr 8=true:=v0
    have q:=b16b8_steps u go (by simp [Result.obligs,b16b8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,va])
    refine ⟨11,b16b8 u,by decide,first.trans q,?_,one.through16b8⟩
    change (if !((if BitVec.ult (s.getMem (u.getReg .x13)) (s.getReg .x11) then 1#64 else 0#64)==0#64)
      then 0x1a2c#64 else 0x16c4#64)=_
    rw [ptr]
    by_cases too:(s.getMem addr).toNat<(s.getReg .x11).toNat
    · have h:=gt.mpr (Or.inr ⟨eq.symm,too⟩)
      simp [BitVec.ult,too,addr,Nat.not_le.mpr h]
    · have h:=Nat.le_of_not_gt (fun larger=>by have g:=gt.mp larger;rw [eq] at g;simpa [too] using g)
      simp [BitVec.ult,too,addr,h]
  · have go:u.pc=0x16ac#64:=by simpa [eq] using whereAt
    have q:=b16ac_steps u go (by trivial)
    have cond:(b16ac u).pc=(if (if BitVec.ult (u.getReg .x15) (s.getReg .x12) then 1#64 else 0#64)==0#64
      then 0x16c4#64 else 0x16b4#64):=rfl
    rw [read] at cond
    by_cases too:(s.getMem (addr+8#64)).toNat<(s.getReg .x12).toNat
    · have reject:(b16ac u).pc=0x16b4#64:=by simpa [BitVec.ult,too] using cond
      have gt':=gt.mpr (Or.inl too)
      have done:=b16b4_steps _ reject (by trivial)
      refine ⟨11,_,by decide,(first.trans q).trans done,?_,one.through16ac.through16b4⟩
      rw [if_neg (Nat.not_le.mpr gt')];rfl
    · have h:=Nat.le_of_not_gt (fun larger=>by have g:=gt.mp larger;exact g.elim too (fun both=>eq both.1.symm))
      refine ⟨10,b16ac u,by decide,first.trans q,?_,one.through16ac⟩
      rw [if_pos h];simpa [BitVec.ult,too] using cond

#check compare_framed
end ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
def writes : List Reg := [.x5,.x10,.x11,.x12,.x13,.x15,.x17]
def free (a:Word) := a.toNat<sp.toNat+200 ∨sp.toNat+296≤a.toNat
structure Frame (s t:MachineState) : Prop where
 regs:RegsPreserved writes s t
 mem:∀ a,free a→t.getMem a=s.getMem a
theorem Frame.trans {s t u:MachineState} (st:Frame s t) (tu:Frame t u) :Frame s u :=
  ⟨fun k hk=>(tu.regs k hk).trans (st.regs k hk),fun a ha=>(tu.mem a ha).trans (st.mem a ha)⟩
private theorem blocked (a:Word) (ha:free a) (off:Word) (inside:200≤off.toNat ∧ off.toNat<296):a≠sp+off:=by
 intro e
 have eq:=congrArg BitVec.toNat e
 simp only [BitVec.toNat_add,show sp.toNat=14679664 from rfl,Nat.mod_eq_of_lt (by omega:14679664+off.toNat<2^64)] at eq
 change a.toNat<14679664+200 ∨14679664+296≤a.toNat at ha
 omega
private theorem keep1600 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1600 s):=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    simp only [b1600,b1600Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
    repeat' first | rw [if_neg (blocked a ha _ (by decide))] | rfl
private theorem keep1630 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1630 s):=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    simp only [b1630,b1630Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
    repeat' first | rw [if_neg (blocked a ha _ (by decide))] | rfl
private theorem keep1654 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1654 s):=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem oracle (s:MachineState) (ans:BitVec 256) (dest:s.getReg .x12=dst):Frame s (writeHash s ans) :=by
  constructor
  · intro k _;exact writeHash_getReg _ _ _
  · intro a ha
    apply writeHash_getMem_ne
    all_goals rw [dest]
    all_goals first
      | exact blocked a ha 200#64 (by decide)
      | exact blocked a ha 208#64 (by decide)
      | exact blocked a ha 216#64 (by decide)
      | exact blocked a ha 224#64 (by decide)
theorem frame (s:MachineState) (raw:Dig) (stack:s.getReg .x2=sp):Frame s (result s raw):=by
  have ptr:(pre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [stack];rfl
  have after:(writeHash (pre s) raw).getReg .x2=sp:=(writeHash_getReg _ _ _).trans stack
  exact (((keep1600 _ stack).trans (keep1630 _ stack)).trans (oracle _ raw ptr)).trans (keep1654 _ after)

theorem Frame.rom {s t:MachineState} (eq:Frame s t) (ro:Initial.ReadOnly s):Initial.ReadOnly t:=
  ro.preserve (fun a bound=>eq.mem a (.inr (by change 14679664+296≤a.toNat;omega)))
theorem Frame.material {s t:MachineState} (eq:Frame s t) (r:Bool) (m:Wire.Material)
    (mat:Wire.RV.outputAt s r m):Wire.RV.outputAt t r m:=
  MaterialFrame.material (fun a lo=>eq.mem a (.inl (by change a.toNat<14679664+200;omega))) r m mat
#print axioms frame
end ShrincsGolfCandidate.Caps2833.Verify.DigestCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Parameters DigitRead
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev digitsBase:Word:=0xdfff01#64
def caps (r : Bool) (l : Fin 4) := address (CAP_offset+4*(23*layer r l))
def opens (r:Bool) (l:Fin 4):Word := .ofNat 64 (0x11000+24*chainBase r l)

structure Input (s : MachineState) (r : Bool) (l : Fin 4) (j : Fin 23) : Prop where
  dig:s.getReg .x16=digitsBase
  cap:s.getReg .x13=caps r l
  chain:s.getReg .x17=opens r l
  stride:s.getReg .x20=24#64
  index:s.getReg .x30=.ofNat 64 j.val

private theorem cells : ∀(r:Bool) (l:Fin 4) (j:Fin 23),
    let base:= (opens r l+BitVec.ofNat 64 j.val*24#64)
    let A:=MaterialView.chainAddr r l j.val
    let C:=address (CAP_offset+4*(23*layer r l+j.val))
    opens r l≠0#64 ∧ base=BitVec.ofNat 64 A ∧ base+8#64=BitVec.ofNat 64 (A+8) ∧
    base+16#64=BitVec.ofNat 64 (A+16) ∧ caps r l+(BitVec.ofNat 64 j.val <<< 2)=C ∧
    accessValid base 8=true ∧ accessValid (base+8#64) 8=true ∧ accessValid (base+16#64) 8=true ∧
    accessValid (digitsBase+BitVec.ofNat 64 j.val) 1=true ∧ accessValid C 4=true := by
  decide +kernel

theorem read (s : MachineState) (pc:s.pc=0x1be4#64) (r : Bool) (m:Wire.Material)
    (l : Fin 4) (j : Fin 23) (inside:j.val<(params r l.val).len) (i:Input s r l j)
    (ro:Initial.ReadOnly s) (mat:Wire.RV.outputAt s r m) (valid:Wire.Valid r m)
    (d:Nat) (small:d<256) (byte:s.getByte (digitsBase+BitVec.ofNat 64 j.val)=.ofNat 8 d) :
    let v:=((layerNodes r m l).chains[j.val]?).getD 0
    Steps verifyImage s 12 15 (finish s) ∧ (finish s).pc=0x1c28#64 ∧
    (finish s).getReg .x5=BitVec.ofNat 64 d ∧ (finish s).getReg .x25=.ofNat 64 ((params r l.val).cap j.val) ∧
    ((finish s).getReg .x10,(finish s).getReg .x12,(finish s).getReg .x11)=ChainModel.nodeOf v ∧ v<ChainSize := by
  obtain ⟨nz,whereAt,one,two,capAddr,ok0,ok1,ok2,okByte,okCap⟩:=cells r l j
  have P:Valid s:=by
    exact ⟨by rw [i.chain];exact nz,by simpa [digitAt,i.dig,i.index] using okByte,
      by simpa [nodeAt,i.chain,i.index,i.stride] using ok0,
      by simpa [nodeAt,i.chain,i.index,i.stride] using ok1,
      by simpa [nodeAt,i.chain,i.index,i.stride] using ok2,
      by simpa [capAt,i.cap,i.index,capAddr] using okCap⟩
  have inst:=steps s pc P
  obtain ⟨p,readDig,readCap,nodes,_⟩:=values s
  rw [digitAt,i.dig,i.index,byte] at readDig
  rw [capAt,i.cap,i.index,capAddr] at readCap
  rw [nodeAt,i.chain,i.stride,i.index,one,two,whereAt] at nodes
  have capValue:=cap_loaded ro r l j inside
  obtain ⟨triple,bound⟩:=MaterialView.chain s r m l j.val inside mat valid
  refine ⟨inst,p,readDig.trans ?_,readCap.trans ?_,nodes.trans triple,bound⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,capValue]

#print axioms read
end ShrincsGolfCandidate.Caps2833.Verify.DigitInput
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Chain ChainModel OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

structure Work (s:MachineState) (l lf tree : Nat) : Prop where
 stack:s.getReg .x2=Chain.sp
 last:s.getReg .x31=Chain.sp+480#64
 nocapture:s.getReg .x19=0#64
 radix:s.getReg .x21=36079#64
 factor:s.getReg .x7=22193#64
 stride:s.getReg .x22=0x100000000#64
 head:s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
 treeId:s.getReg .x14=.ofNat 64 tree

theorem header_eq (l lf j d : Nat) : (BitVec.ofNat 64 (24+256*l+4096*lf)+(BitVec.ofNat 64 j <<< 24)+(BitVec.ofNat 64 d <<< 32))=header l lf j d :=by
  apply BitVec.eq_of_toNat_eq
  simp only [header,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega

def modified : List Reg := [.x5,.x10,.x11,.x12,.x24,.x25,.x26,.x27]

private theorem keep_b1be4 (s:MachineState):RegsPreserved modified s (b1be4 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1be8 (s:MachineState):RegsPreserved modified s (b1be8 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1bec (s:MachineState):RegsPreserved modified s (b1bec s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1bf0 (s:MachineState):RegsPreserved modified s (b1bf0 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1c10 (s:MachineState):RegsPreserved modified s (b1c10 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1c24 (s:MachineState):RegsPreserved modified s (b1c24 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1c28 (s:MachineState):RegsPreserved modified s (b1c28 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1c38 (s:MachineState):RegsPreserved modified s (b1c38 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1c60 (s:MachineState):RegsPreserved modified s (b1c60 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl

private theorem setup_keeps (s:MachineState) : RegsPreserved modified s (setup (DigitRead.finish s)) := by
  intro k hk
  exact (keep_b1c60 (b1c38 (b1c28 (b1c24 (b1c10 (b1bf0 (b1bec (b1be8 (b1be4 s)))))))) k hk).trans ((keep_b1c38 (b1c28 (b1c24 (b1c10 (b1bf0 (b1bec (b1be8 (b1be4 s))))))) k hk).trans ((keep_b1c28 (b1c24 (b1c10 (b1bf0 (b1bec (b1be8 (b1be4 s)))))) k hk).trans ((keep_b1c24 (b1c10 (b1bf0 (b1bec (b1be8 (b1be4 s))))) k hk).trans ((keep_b1c10 (b1bf0 (b1bec (b1be8 (b1be4 s)))) k hk).trans ((keep_b1bf0 (b1bec (b1be8 (b1be4 s))) k hk).trans ((keep_b1bec (b1be8 (b1be4 s)) k hk).trans ((keep_b1be8 (b1be4 s) k hk).trans ((keep_b1be4 s k hk)))))))))

private theorem setup_outside (s:MachineState) (ss:s.getReg .x2=Chain.sp)
    (last:s.getReg .x31=Chain.sp+480#64) (a:Word) (outside:Chain.Outside a) :
    (setup s).getMem a=s.getMem a :=by
  let u:=b1c28 s
  have us:u.getReg .x2=Chain.sp:=ss
  have ul:u.getReg .x31=Chain.sp+480#64:=last
  have exclude (o:Nat) (between:416≤o ∧ o<512) : a≠Chain.sp+BitVec.ofNat 64 o:=by
    intro eq
    have observed:=congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,show Chain.sp.toNat=14679056 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at observed
    change a.toNat<14679472 ∨ 14679568≤a.toNat at outside
    omega
  change (b1c38 u).getMem a=u.getMem a
  simp only [b1c38,Result.toState_getMem,b1c38Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,us,ul]
  simp only [BitVec.add_zero,show sp+480#64+8#64=sp+488#64 from rfl,show sp+480#64+16#64=sp+496#64 from rfl,show sp+480#64+24#64=sp+504#64 from rfl]
  repeat' first
    | rw [if_neg (show a≠_ from exclude 448 (by decide))]
    | rw [if_neg (show a≠_ from exclude 456 (by decide))]
    | rw [if_neg (show a≠_ from exclude 480 (by decide))]
    | rw [if_neg (show a≠_ from exclude 488 (by decide))]
    | rw [if_neg (show a≠_ from exclude 496 (by decide))]
    | rw [if_neg (show a≠_ from exclude 504 (by decide))]
    | rfl

theorem run (s:MachineState) (pc:s.pc=0x1be4#64) (r:Bool) (m:Wire.Material) (l:Fin 4)
    (lf tree rank : Nat) (j:Fin 23) (inside:j.val<(params r l.val).len)
    (input:Input s r l j) (work:Work s l.val lf tree) (ro:Initial.ReadOnly s)
    (mat:Wire.RV.outputAt s r m) (valid:Wire.Valid r m)
    (d cap : Nat) (dc:d≤cap) (fits:cap<256) (cp:cap=(params r l.val).cap j.val)
    (digit:d=digits (params r l.val) rank j.val)
    (byte:s.getByte (digitsBase+BitVec.ofNat 64 j.val)=.ofNat 8 d) :
  let v:=((layerNodes r m l).chains[j.val]?).getD 0
  SimRun verifyImage s (HtOracle.chain l lf tree j.val (cap-d) d v) (33+26*(cap-d)) (fun t ans fee=>
    t.pc=0x1b94#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=nodeOf ans ∧
    ans<ChainSize ∧ Chain.Frame t (.ofNat 64 tree) ∧ RegsPreserved modified s t ∧
    (∀ a,Chain.Outside a → t.getMem a=s.getMem a) ∧ fee=(ExecCost.mk 27 33 0 0).add (digitCost cap d)) :=by
  let u:=DigitRead.finish s
  let v:=((layerNodes r m l).chains[j.val]?).getD 0
  obtain ⟨step,reach,readD,readC,readNode,vsmall⟩:=read s pc r m l j inside input ro mat valid d (by omega) byte
  obtain ⟨init,atBranch⟩:=setup_exec u reach work.stack work.last work.nocapture
  have setupArg:=setup_args u work.stack work.last work.nocapture work.radix work.factor work.stride d cap readD (cp ▸ readC)
  have hj:u.getReg .x30=.ofNat 64 j.val:=input.index
  have hh:u.getReg .x8=.ofNat 64 (24+256*l.val+4096*lf):=work.head
  have treeWord:u.getReg .x14=.ofNat 64 tree:=work.treeId
  have hdr:queryHeader u=header l lf j.val d:=by rw [queryHeader,hh,hj,readD,header_eq]
  rw [hdr,treeWord,readNode] at setupArg
  have body:=dispatch_chain (setup u) atBranch l.val lf tree j.val d cap v setupArg dc (by omega) vsmall
  apply (SimRun.steps_then (step.trans init) body).conseq (by omega)
  rintro t ans fee ⟨sub,⟨dest,node,size,frame,regs,ram,charge⟩,_,rfl⟩ _
  refine ⟨dest,node,size,frame,?_,?_,by rw [charge]⟩
  · intro k hk
    have sub:k∉clobbered:=by cases k <;>simp [modified,clobbered] at *
    exact (regs k sub).trans (setup_keeps s k hk)
  · intro a ha
    exact (ram a ha).trans ((setup_outside u work.stack work.last a ha).trans ((DigitRead.values s).2.2.2.2 a))

#check run
end ShrincsGolfCandidate.Caps2833.Verify.DigitInput
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitCommit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Chain ChainModel OracleComp OracleSpec DigitInput LeafPrefix
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem commit (s:MachineState) (pc:s.pc=0x1b94#64) (ss:s.getReg .x2=Chain.sp)
    (out:s.getReg .x23=DigitStore.src) (xs:List Nat) (len l lf tree val:Nat)
    (prev:State s xs len l lf tree) (more:xs.length<len)
    (ix:s.getReg .x30=.ofNat 64 xs.length) (ls:s.getReg .x28=.ofNat 64 len)
    (node:(s.getReg .x10,s.getReg .x12,s.getReg .x11)=nodeOf val) (small:val<ChainSize) :
    let t:=DigitStore.saved s
    Steps verifyImage s 20 20 t ∧ State t (xs++[val]) len l lf tree ∧
    t.pc=(if xs.length+1=len then 0x1d00#64 else 0x1be4#64) ∧
    t.getReg .x30=.ofNat 64 (xs.length+1) :=by
  have limits:=prev.bounds
  let j:Fin 23:=⟨xs.length,by omega⟩
  have done:=DigitStore.run s pc ss out j ix
  have memory:=DigitStore.words s ss out j ix val (LeafHash.high xs) node small prev.transposed (high_small xs prev.canonical)
  have both:=DigitStore.next s
  rw [ix,ls] at both
  have index:BitVec.ofNat 64 xs.length+1=BitVec.ofNat 64 (xs.length+1):=by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (1:Word).toNat=1 from rfl];omega
  have test:((BitVec.ofNat 64 (xs.length+1))==(BitVec.ofNat 64 len))=decide (xs.length+1=len):=by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      have q:=congrArg BitVec.toNat (eq_of_beq yes)
      simp only [BitVec.toNat_ofNat] at q
      exact decide_eq_true (by omega)
    · intro yes;rw [of_decide_eq_true yes];simp
  rw [index,test] at both
  exact ⟨done,prev.snoc more val small memory,by simpa only [decide_eq_true_eq] using both.2,both.1⟩
#print axioms commit
end ShrincsGolfCandidate.Caps2833.Verify.DigitCommit
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Chain ChainModel OracleComp OracleSpec DigitInput LeafPrefix
set_option autoImplicit false
set_option maxHeartbeats 650000

def modified:List Reg:=[.x5,.x10,.x11,.x12,.x24,.x25,.x26,.x27,.x30]

theorem bound (r:Bool) (l:Fin 4):
  (params r l.val).len≤23 ∧ ∀j:Fin 23,(params r l.val).cap j.val<256:=by
  cases r <;>fin_cases l <;>decide +kernel

theorem cost (cap d:Nat) :
    ((ExecCost.mk 27 33 0 0).add (digitCost cap d)).cycles+20≤62+167*(cap-d):=by
  by_cases e:cap=d <;>simp [digitCost,e,ExecCost.add] <;>omega

theorem run (s:MachineState) (pc:s.pc=0x1be4#64) (r:Bool) (m:Wire.Material) (l:Fin 4)
    (lf tree rank:Nat) (k:Fin (params r l.val).len) (j:Fin 23) (index:k.val=j.val)
    (args:DigitInput.Input s r l j) (work:Work s l.val lf tree) (ro:Initial.ReadOnly s)
    (mat:Wire.RV.outputAt s r m) (valid:Wire.Valid r m)
    (byte:s.getByte (digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params r l.val) rank k.val))
    (xs:List Nat) (len:xs.length=k.val) (prev:State s xs (params r l.val).len l lf tree)
    (out:s.getReg .x23=DigitStore.src) (maxlen:s.getReg .x28=.ofNat 64 (params r l.val).len) :
    let z:=params r l.val;let cap:=z.cap k.val;let d:=digits z rank k.val
    let node:=((layerNodes r m l).chains[k.val]?).getD 0
    SimRun verifyImage s (HtOracle.chain l lf tree k.val (cap-d) d node) (53+26*(cap-d)) (fun t ans fee=>
      State t (xs++[ans]) z.len l lf tree ∧ t.pc=(if k.val+1=z.len then 0x1d00#64 else 0x1be4#64) ∧
      t.getReg .x30=.ofNat 64 (k.val+1) ∧ RegsPreserved modified s t ∧
      DigitStable.frame s t ∧ fee.cycles≤62+167*(cap-d)) :=by
  let z:=params r l.val
  let cap:=z.cap k.val;let d:=digits z rank k.val
  have inside:j.val<z.len:=index ▸ k.isLt
  have dc:d≤cap:=digits_le r l rank k
  have fits:cap<256:=by change (params r l.val).cap k.val<256;rw [index];exact (bound r l).2 j
  have chain:=DigitInput.run s pc r m l lf tree rank j inside args work ro mat valid d cap dc fits
    (congrArg z.cap index) (congrArg (digits z rank) index) byte
  let n:=26*(cap-d)
  have joined:SimRun verifyImage s (HtOracle.chain l lf tree j.val (cap-d) d (((layerNodes r m l).chains[j.val]?).getD 0))
      ((33+n)+20) (fun t ans fee=>
        State t (xs++[ans]) z.len l lf tree ∧ t.pc=(if k.val+1=z.len then 0x1d00#64 else 0x1be4#64) ∧
        t.getReg .x30=.ofNat 64 (k.val+1) ∧ RegsPreserved modified s t ∧
        DigitStable.frame s t ∧ fee.cycles≤62+167*(cap-d)):=by
    apply chain.then_steps_var (M:=20)
    rintro u ans fee ⟨atStore,node,small,_,regs,ram,charge⟩ _
    have ss:u.getReg .x2=Chain.sp:=(regs _ (by decide)).trans work.stack
    have output:u.getReg .x23=DigitStore.src:=(regs _ (by decide)).trans out
    have ix:u.getReg .x30=.ofNat 64 j.val:=(regs _ (by decide)).trans args.index
    have ln:u.getReg .x28=.ofNat 64 z.len:=(regs _ (by decide)).trans maxlen
    have data:=prev.keep ram
    have more:xs.length<z.len:=by rw [len];exact k.isLt
    have arr:=DigitStore.words u ss output j ix ans (LeafHash.high xs) node small data.transposed
      (by rw [←index,←len];exact high_small xs data.canonical)
    obtain ⟨step,next,whereAt,increment⟩:=DigitCommit.commit u atStore ss output xs z.len l lf tree ans data more
      (by rw [len,index];exact ix) ln node small
    refine ⟨20,20,DigitStore.saved u,le_rfl,step,next,?_,?_,?_,?_,?_⟩
    · simpa only [len] using whereAt
    · simpa only [len] using increment
    · intro a ha
      have h1:a∉DigitInput.modified:=by cases a <;>simp [modified,DigitInput.modified] at *
      have h2:a∉[Reg.x5,.x10,.x11,.x12,.x24,.x30]:=by cases a <;>simp [modified] at *
      exact ((DigitStable.saved_regs u) a h2).trans (regs a h1)
    · intro a ha
      exact (DigitStable.stored u j ans _ arr a ha).trans (ram _ (DigitStable.chain a ha))
    · rw [charge]
      exact cost cap d
  rw [←index] at joined
  apply joined.conseq (by change 33+26*(cap-d)+20≤53+26*(cap-d);omega)
  intros;assumption

#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.DigitIteration
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitVector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Chain ChainModel OracleComp OracleSpec DigitInput LeafPrefix
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Fixed (s:MachineState) (r:Bool) (l:Fin 4) (m:Wire.Material) (lf tree rank:Nat) : Prop where
 work:Work s l.val lf tree
 dig:s.getReg .x16=digitsBase
 cap:s.getReg .x13=caps r l
 chain:s.getReg .x17=opens r l
 stride:s.getReg .x20=24#64
 out:s.getReg .x23=DigitStore.src
 len:s.getReg .x28=.ofNat 64 (params r l.val).len
 rom:Initial.ReadOnly s
 material:Wire.RV.outputAt s r m
 bytes:∀j:Fin 23,j.val<(params r l.val).len→
   s.getByte (digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params r l.val) rank j.val)

theorem Fixed.keep {s t:MachineState} {r:Bool} {l:Fin 4} {m:Wire.Material} {lf tree rank:Nat}
    (f:Fixed s r l m lf tree rank) (regs:RegsPreserved DigitIteration.modified s t)
    (ram:DigitStable.frame s t) : Fixed t r l m lf tree rank :=by
  constructor
  · exact ⟨(regs _ (by decide)).trans f.work.stack,(regs _ (by decide)).trans f.work.last,
      (regs _ (by decide)).trans f.work.nocapture,(regs _ (by decide)).trans f.work.radix,
      (regs _ (by decide)).trans f.work.factor,(regs _ (by decide)).trans f.work.stride,
      (regs _ (by decide)).trans f.work.head,(regs _ (by decide)).trans f.work.treeId⟩
  · exact (regs _ (by decide)).trans f.dig
  · exact (regs _ (by decide)).trans f.cap
  · exact (regs _ (by decide)).trans f.chain
  · exact (regs _ (by decide)).trans f.stride
  · exact (regs _ (by decide)).trans f.out
  · exact (regs _ (by decide)).trans f.len
  · exact DigitStable.rom ram f.rom
  · exact DigitStable.material ram r m f.material
  · intro j hj;exact (DigitStable.byte ram j).trans (f.bytes j hj)

structure Invariant (start s:MachineState) (r:Bool) (l:Fin 4) (m:Wire.Material)
    (lf tree rank:Nat) (xs:List Nat) (ks:List (Fin (params r l.val).len)) : Prop where
 fixed:Fixed s r l m lf tree rank
 packed:State s xs (params r l.val).len l lf tree
 index:s.getReg .x30=.ofNat 64 xs.length
 pc:s.pc=if xs.length=(params r l.val).len then 0x1d00#64 else 0x1be4#64
 size:xs.length+ks.length=(params r l.val).len
 sequence:∀i:Fin ks.length,(ks[i.val]).val=xs.length+i.val
 regs:RegsPreserved DigitIteration.modified start s
 mem:DigitStable.frame start s

theorem run (s:MachineState) (r:Bool) (l:Fin 4) (m:Wire.Material) (lf tree rank:Nat)
    (pc:s.pc=0x1be4#64) (init:Fixed s r l m lf tree rank) (zero:s.getReg .x30=0#64)
    (packed:State s [] (params r l.val).len l lf tree) (valid:Wire.Valid r m)
    (rankFits:rank<(params r l.val).words) :
    let z:=params r l.val
    SimRun verifyImage s (HtOracle.ends r l tree lf rank (layerNodes r m l).chains)
      (53*z.len+26*(z.caps.sum-z.weight)) (fun t xs fee=>
        t.pc=0x1d00#64 ∧ xs.length=z.len ∧ State t xs z.len l lf tree ∧
        RegsPreserved DigitIteration.modified s t ∧ DigitStable.frame s t ∧
        fee.cycles≤62*z.len+167*(z.caps.sum-z.weight)) :=by
  let z:=params r l.val
  let inv:=fun t xs ks=>Invariant s t r l m lf tree rank xs ks
  have size:0<z.len:=by cases r <;>fin_cases l <;>decide +kernel
  have initial:inv s [] (List.ofFn (fun k:Fin z.len=>k)):=by
    exact ⟨init,packed,zero,by change s.pc=(if 0=z.len then _ else _);rw [if_neg (Nat.ne_of_lt size)];exact pc,
      by simp [z],by intro i;simp,fun _ _=>rfl,fun _ _=>rfl⟩
  apply (EndRun.vector r l tree lf rank (layerNodes r m l).chains rankFits inv ?_ s initial).conseq le_rfl
  · rintro t xs fee ⟨done,cost⟩ _
    have n:xs.length=(params r l.val).len:=by simpa using done.size
    exact ⟨by simpa [n] using done.pc,n,done.packed,done.regs,done.mem,cost⟩
  · intro t xs k ks prev
    have first:k.val=xs.length:=by simpa using prev.sequence ⟨0,by simp⟩
    have hi:=k.isLt
    let j:Fin 23:=⟨k.val,lt_of_lt_of_le hi (DigitIteration.bound r l).1⟩
    have pc':t.pc=0x1be4#64:=by rw [prev.pc,if_neg (by omega)]
    have args:DigitInput.Input t r l j:=⟨prev.fixed.dig,prev.fixed.cap,prev.fixed.chain,prev.fixed.stride,first ▸ prev.index⟩
    have result:=DigitIteration.run t pc' r m l lf tree rank k j rfl args prev.fixed.work prev.fixed.rom
      prev.fixed.material valid (prev.fixed.bytes j hi) xs first.symm prev.packed prev.fixed.out prev.fixed.len
    apply result.conseq le_rfl
    rintro u ans fee ⟨packed',pc'',increment,regs,frame,price⟩ _
    refine ⟨⟨prev.fixed.keep regs frame,packed',?_,?_,?_,?_,fun a ha=>(regs a ha).trans (prev.regs a ha),
      fun a ha=>(frame a ha).trans (prev.mem a ha)⟩,price⟩
    · simpa only [List.length_append,List.length_singleton,first] using increment
    · simpa only [List.length_append,List.length_singleton,first] using pc''
    · have h:=prev.size;simp only [List.length_cons] at h;simp;omega
    · intro i
      have bound:i.val+1<(k::ks).length:=by simpa using i.isLt
      have h:=prev.sequence ⟨i.val+1,bound⟩
      change (ks[i.val]).val=xs.length+(i.val+1) at h
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1 i.val] using h

#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.DigitVector
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HeightLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev sp:Word:=0xdffe70#64
def row (r:Bool) (l:Fin 4):=address (HH_offset+4*layer r l)
def base (r:Bool):=address (HH_offset+(if r then 16 else 0))
private theorem geometry (r:Bool) (l:Fin 4) :
  base r+(BitVec.ofNat 64 l.val<<<2)=row r l ∧ accessValid (row r l) 4=true ∧
  alignToDword (row r l)≠sp+88#64 :=by cases r <;>fin_cases l <;>decide +kernel

theorem first (s:MachineState) (p:s.pc=0x158c#64) (ss:s.getReg .x2=sp) (r:Bool) (l:Fin 4)
    (layerId:s.getReg .x30=.ofNat 64 l.val) (saved:s.getMem (sp+40#64)=base r) :
    let t:=b158c s
    Steps verifyImage s 4 4 t ∧ t.pc=0x159c#64 ∧ t.getReg .x10=row r l ∧
    (∀ a,t.getMem a=if a=sp+88#64 then s.getReg .x27 else s.getMem a) :=by
  refine ⟨b158c_steps s p ?_,rfl,?_,?_⟩
  · simp only [Result.obligs,b158cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss]
    decide +kernel
  · change s.getMem (s.getReg .x2+40#64)+(s.getReg .x30<<<2)=_
    rw [ss,saved,layerId,(geometry r l).1]
  · intro a
    simp only [b158c,b158cSym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,ss]

theorem load (s:MachineState) (p:s.pc=0x158c#64) (ss:s.getReg .x2=sp) (r:Bool) (l:Fin 4)
    (layerId:s.getReg .x30=.ofNat 64 l.val) (saved:s.getMem (sp+40#64)=base r)
    (ro:Initial.ReadOnly s) :
    let t:=b159c (b158c s)
    Steps verifyImage s 5 5 t ∧ t.pc=0x15a0#64 ∧ t.getReg .x24=.ofNat 64 (params r l.val).height ∧
    (∀ a,t.getMem a=if a=sp+88#64 then s.getReg .x27 else s.getMem a) :=by
  let u:=b158c s
  obtain ⟨prev,pc,adr,frame⟩:=first s p ss r l layerId saved
  have addr:u.getReg .x10+signExtend12 0#12=row r l:=by
    rw [adr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt (row r l).isLt]
  have next:=b159c_steps u pc (by rw [addr];exact (geometry r l).2.1)
  have old:u.getWord32 (row r l)=s.getWord32 (row r l):=by
    unfold MachineState.getWord32
    rw [frame,if_neg (geometry r l).2.2]
  have read:(s.getWord32 (row r l)).toNat=(params r l.val).height:=(layout_loaded ro r l).2.1
  have small:(params r l.val).height<2^32:=by cases r <;>fin_cases l <;>decide +kernel
  have num:s.getWord32 (row r l)=.ofNat 32 (params r l.val).height:=
    BitVec.eq_of_toNat_eq (read.trans (Nat.mod_eq_of_lt small).symm)
  refine ⟨prev.trans next,rfl,?_,frame⟩
  change (u.getWord32 (u.getReg .x10+signExtend12 0#12)).signExtend 64=_
  rw [addr,old,num];cases r <;>fin_cases l <;>rfl

#check load
end ShrincsGolfCandidate.Caps2833.Verify.HeightLoad
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffc10#64
abbrev fork (s:MachineState):=b1b08 (b1af4 s)
abbrev branch (r:Bool) (l:Fin 4) := r && decide (l.val=3)
def picked (s:MachineState) (r:Bool) (l:Fin 4) :=
  if branch r l then b1b24 (fork s) else b1b1c (fork s)
abbrev ready (s:MachineState) (r:Bool) (l:Fin 4) := b1b60 (b1b30 (picked s r l))
structure Inputs (s:MachineState) (r:Bool) (l:Fin 4) : Prop where
 stack : s.getReg .x2=sp
 route : s.getReg .x11=if r then 1#64 else 0#64
 layerId : s.getReg .x12=.ofNat 64 l.val
 length : s.getReg .x28=.ofNat 64 (params r l.val).len

private theorem shape:∀(r:Bool) (l:Fin 4), BitVec.ofNat 64 (params r l.val).len≠0#64 :=by
 intro r (l:Fin 4);cases r <;>fin_cases l <;>decide +kernel

theorem steps (s:MachineState) (pc:s.pc=0x1af4#64) (r:Bool) (l:Fin 4) (a:Inputs s r l) :
  let n:=if branch r l then 38 else 37
  let c:=if branch r l then 47 else 46
  Steps verifyImage s n c (ready s r l) ∧ (ready s r l).pc=0x1be4#64 :=by
  let t:=b1af4 s
  have p1:=b1af4_steps s pc (by simp [Result.obligs,b1af4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,sp] <;> decide)
  have tpc:t.pc=0x1b08#64:=by
    change (if s.getReg .x28==0#64 then _ else _)=_
    simp [a.length,shape r l,E.eval]
  have p2:=b1b08_steps t tpc (by trivial)
  have branches:(fork s).pc=(if branch r l then 0x1b24#64 else 0x1b1c#64):=by
    have rt:t.getReg .x11=if r then 1#64 else 0#64:=a.route
    have lt:t.getReg .x12=.ofNat 64 l.val:=a.layerId
    change (b1b08 t).pc=_
    simp only [b1b08,b1b08Sym.res,Result.toState_pc,E.eval,BinOp.eval,CmpOp.eval,rt,lt]
    cases r <;>fin_cases l <;>rfl
  have tail (u:MachineState) (here:u.pc=0x1b30#64):
    Steps verifyImage u 25 31 (b1b60 (b1b30 u)):=
    (b1b30_steps u here (by trivial)).trans (b1b60_steps _ rfl (by trivial))
  by_cases z:branch r l=true
  · rw [if_pos z] at branches
    have p3:=b1b24_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail _ rfl)
    simpa only [picked,ready,z,if_true] using And.intro allSteps (show (b1b60 (b1b30 (b1b24 (fork s)))).pc=0x1be4#64 from rfl)
  · rw [if_neg z] at branches
    have p3:=b1b1c_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail _ rfl)
    simpa [picked,ready,z] using And.intro allSteps (show (b1b60 (b1b30 (b1b1c (fork s)))).pc=0x1be4#64 from rfl)

#print axioms steps
end ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffe70#64
def ptr (r:Bool) (l:Fin 4):Word:=address (LLBASE_offset+4*layer r l)
def addr (r:Bool) (l:Fin 4):Word:=.ofNat 64 (0x11000+24*chainBase r l)

structure Input (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) : Prop where
 stack:s.getReg .x2=sp
 routeOff:s.getMem (sp+104#64)=if r then 16#64 else 0#64
 layerOff:s.getMem (sp+96#64)=.ofNat 64 (4*l.val)
 route:s.getMem (sp+8#64)=if r then 1#64 else 0#64
 layerId:s.getReg .x23=.ofNat 64 l.val
 leaf:s.getReg .x27=.ofNat 64 lf
 parent:s.getReg .x18=.ofNat 64 tree
 rom:Initial.ReadOnly s

structure Args (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) : Prop where
 stack:s.getReg .x2=sp
 link:s.getReg .x1=0x1848#64
 result:s.getReg .x10=sp+120#64
 route:s.getReg .x11=if r then 1#64 else 0#64
 layerId:s.getReg .x12=.ofNat 64 l.val
 leaf:s.getReg .x13=.ofNat 64 lf
 treeId:s.getReg .x14=.ofNat 64 tree
 skip:s.getReg .x15=0xffffffffffffffff#64
 digits:s.getReg .x16=sp+145#64
 nodes:s.getReg .x17=addr r l

theorem index (r:Bool) (l:Fin 4) :
  (0xffc494#64+(if r then 16#64 else 0#64))+.ofNat 64 (4*l.val)=ptr r l ∧
  accessValid (ptr r l) 4=true ∧
  ((.ofNat 64 (chainBase r l):Word)*24#64+0x11000#64)=addr r l :=by
  cases r <;>fin_cases l <;>decide +kernel

theorem readAt (s:MachineState) (r:Bool) (l:Fin 4) (rom:Initial.ReadOnly s) :
    (s.getWord32 (ptr r l)).zeroExtend 64=.ofNat 64 (chainBase r l) :=by
  have v:=(layout_loaded rom r l).2.2.2.2.2.1
  have n: ((List.range l.val).map (fun i=>(params r i).len)).sum=chainBase r l ∧ chainBase r l<2^64:=by
    cases r <;>fin_cases l <;>decide +kernel
  change (s.getWord32 (ptr r l)).toNat=_ at v
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,v,n.1]

#check readAt
end ShrincsGolfCandidate.Caps2833.Verify.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem first (s:MachineState) (p:s.pc=0x17f0#64) (ss:s.getReg .x2=sp) :
    Steps verifyImage s 6 6 (b17f0 s) ∧ (b17f0 s).pc=0x1808#64 ∧
    (b17f0 s).getReg .x2=sp ∧ (∀q,(b17f0 s).getMem q=s.getMem q) :=
  ⟨b17f0_steps s p (by simp only [Result.obligs,b17f0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss];decide),rfl,ss,fun _=>rfl⟩

private theorem zero (x:Word) : x+signExtend12 0#12=x:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]

theorem load (s:MachineState) (p:s.pc=0x1808#64) (r:Bool) (l:Fin 4) (q:s.getReg .x10=ptr r l)
    (value:(s.getWord32 (ptr r l)).zeroExtend 64=BitVec.ofNat 64 (chainBase r l)):
    Steps verifyImage s 1 1 (b1808 s) ∧ (b1808 s).pc=0x180c#64 ∧
    (b1808 s).getReg .x10=BitVec.ofNat 64 (chainBase r l):=by
  refine ⟨b1808_steps s p (by rw [zero,q];exact (index r l).2.1),?_,?_⟩
  · change s.pc+4#64=_;rw [p];rfl
  · change (s.getWord32 (s.getReg .x10+signExtend12 0#12)).zeroExtend 64=_
    rw [zero,q,value]

theorem last (b:MachineState) (bp:b.pc=0x180c#64) (r:Bool) (l:Fin 4) (lf tree:Nat)
    (ss:b.getReg .x2=sp) (val:b.getReg .x10=BitVec.ofNat 64 (chainBase r l))
    (route:b.getMem (sp+8#64)=if r then 1#64 else 0#64)
    (layer:b.getReg .x23=BitVec.ofNat 64 l.val) (leaf:b.getReg .x27=BitVec.ofNat 64 lf) (treeAt:b.getReg .x18=BitVec.ofNat 64 tree) :
    let t:=b183c (b180c b)
    Steps verifyImage b 15 18 t ∧ t.pc=0x1a6c#64 ∧ Args t r l lf tree ∧
    ∀ q,t.getMem q=if q=sp+80#64 then BitVec.ofNat 64 l.val else b.getMem q :=by
  have C:=b180c_steps b bp (by simp only [Result.obligs,b180cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss];decide)
  have D:=b183c_steps (b180c b) rfl (by trivial)
  refine ⟨C.trans D,rfl,?_,?_⟩
  · refine ⟨ss,rfl,?_,?_,?_,leaf,treeAt,rfl,?_,?_⟩
    · change b.getReg .x2+120#64=_;rw [ss]
    · change b.getMem (b.getReg .x2+8#64)=_;rw [ss];exact route
    · change BinOp.eval (.w .add) (b.getReg .x23) 0#64=_
      rw [layer];fin_cases l <;>rfl
    · change b.getReg .x2+145#64=_;rw [ss]
    · change b.getReg .x10*24#64+0x11000#64=_
      rw [val,(index r l).2.2]
  · intro q
    change (b180c b).getMem q=_
    simp only [b180c,b180cSym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,ss,layer]

#check first
#check load
#check last
end ShrincsGolfCandidate.Caps2833.Verify.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def finish (s:MachineState):=b183c (b180c (b1808 (b17f0 s)))

private theorem offset (s:MachineState) :
    (b17f0 s).getReg .x10=(0xffc494#64+s.getMem (s.getReg .x2+104#64))+s.getMem (s.getReg .x2+96#64):=by
  simp only [b17f0,b17f0Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval]
  rw [BitVec.add_comm (s.getMem _) 0xffc494#64]

private theorem sameA (s:MachineState):
    RegsPreserved [.x10,.x11] s (b17f0 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem sameB (a:MachineState):
    RegsPreserved [.x10] a (b1808 a) ∧ (∀q,(b1808 a).getMem q=a.getMem q) :=by
  refine ⟨?_,fun _=>rfl⟩
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl

theorem enter (s:MachineState) (pc:s.pc=0x17f0#64) (r:Bool) (l:Fin 4) (lf tree:Nat)
    (env:Input s r l lf tree) :
    Steps verifyImage s 22 25 (finish s) ∧ (finish s).pc=0x1a6c#64 ∧
    Args (finish s) r l lf tree ∧
    ∀ a,(finish s).getMem a=if a=sp+80#64 then .ofNat 64 l.val else s.getMem a :=by

  let a:=b17f0 s
  let b:=b1808 a
  obtain ⟨moveA,pcA,spA,memA⟩:=first s pc env.stack
  have target:a.getReg .x10=ptr r l:=by
    change (b17f0 s).getReg .x10=_
    rw [offset,env.stack,env.routeOff,env.layerOff,(index r l).1]
  have value:(a.getWord32 (ptr r l)).zeroExtend 64=BitVec.ofNat 64 (chainBase r l):=by
    exact readAt a r l (env.rom.preserve (fun q _=>memA q))
  obtain ⟨moveB,pcB,seen⟩:=load a pcA r l target value
  have memB:∀q,b.getMem q=s.getMem q:=fun q=>((sameB a).2 q).trans (memA q)
  have stB:b.getReg .x2=sp:=((sameB a).1 _ (by decide)).trans spA
  have regB (k:Reg) (h:k∉[Reg.x10,.x11]):b.getReg k=s.getReg k:=
    by
    have hk:k∉[Reg.x10]:=by intro mem;apply h;cases k <;>simp_all
    exact ((sameB a).1 k hk).trans (sameA s k h)
  obtain ⟨tail,dest,args,frame⟩:=last b pcB r l lf tree stB seen ((memB _).trans env.route)
    ((regB _ (by decide)).trans env.layerId) ((regB _ (by decide)).trans env.leaf) ((regB _ (by decide)).trans env.parent)
  refine ⟨(moveA.trans moveB).trans tail,dest,args,?_⟩
  intro q
  change (b183c (b180c b)).getMem q=_
  rw [frame,memB]
#print axioms enter
end ShrincsGolfCandidate.Caps2833.Verify.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffc10#64
abbrev caller : Word := 0xdffe70#64
abbrev head (s : MachineState) := b1acc (b1a9c (b1a6c s))
abbrev lengthState (s : MachineState) := b1af0 (head s)
def lenSlot (r : Bool) (l : Fin 4) := address (LL_offset+4*layer r l)
set_option linter.unusedSimpArgs false

theorem first_frame (s : MachineState) (p:s.pc=0x1a6c#64) (ss:s.getReg .x2=caller) :
    Steps verifyImage s 12 12 (b1a6c s) ∧ (b1a6c s).pc=0x1a9c#64 ∧ (b1a6c s).getReg .x2=sp := by
  refine ⟨b1a6c_steps s p ?_,rfl,?_⟩
  · simp only [Result.obligs,b1a6cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
    decide +kernel
  · change s.getReg .x2+0xfffffffffffffda0#64=sp
    rw [ss];rfl

theorem second_frame (s : MachineState) (p:s.pc=0x1a9c#64) (ss:s.getReg .x2=sp) :
    Steps verifyImage s 12 12 (b1a9c s) ∧ (b1a9c s).pc=0x1acc#64 ∧ (b1a9c s).getReg .x2=sp := by
  refine ⟨b1a9c_steps s p ?_,rfl,ss⟩
  simp only [Result.obligs,b1a9cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide +kernel

theorem table_pointer (s : MachineState) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    (b1acc s).getReg .x10=lenSlot r l :=by
  simp only [b1acc,Result.toState_getReg,b1accSym.res,RegFile.get,E.eval,BinOp.eval,rr,ll]
  cases r <;>fin_cases l <;>rfl

#check first_frame
#check second_frame
#check table_pointer
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem first_regs (s:MachineState) :
    (b1a6c s).getReg .x11=s.getReg .x11 ∧ (b1a6c s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem second_regs (s:MachineState) :
    (b1a9c s).getReg .x11=s.getReg .x11 ∧ (b1a9c s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem pointer_frame (s:MachineState) (p:s.pc=0x1acc#64) :
    Steps verifyImage s 9 9 (b1acc s) ∧ (b1acc s).pc=0x1af0#64 ∧
    (b1acc s).getReg .x2=s.getReg .x2 := ⟨b1acc_steps s p (by trivial),rfl,rfl⟩
theorem length_frame (s:MachineState) (p:s.pc=0x1af0#64)
    (va:accessValid (s.getReg .x10) 4=true) :
    Steps verifyImage s 1 1 (b1af0 s) ∧ (b1af0 s).pc=0x1af4#64 ∧
    (b1af0 s).getReg .x2=s.getReg .x2 :=by
  have add_zero (x:Word) : x+signExtend12 0#12=x :=by
    change x+(0:Word)=x; exact BitVec.add_zero x
  refine ⟨b1af0_steps s p (by rw [add_zero];exact va),?_,rfl⟩
  change s.pc+4=0x1af4#64;rw [p];rfl
#check length_frame
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end
