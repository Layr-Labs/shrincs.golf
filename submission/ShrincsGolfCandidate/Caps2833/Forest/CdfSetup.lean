import ShrincsGolfCandidate.Caps2833.Forest.CdfProbe
import ShrincsGolfCandidate.Caps2833.Verify.CarryDigest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem setup (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33b0) (row : CdfRom.Row)
    (lo hi : Nat) (ls : s.getReg .x19=.ofNat 64 lo) (hs : s.getReg .x26=.ofNat 64 hi)
    (bounds : hi+lo<2^31) (prodBound : ((lo+hi)/2)*row.bits<2^31)
    (bits : s.getReg .x23=.ofNat 64 row.bits)
    (pointer : s.getReg .x25=locationAt sg (offsetOf sg 0xffdf0c 0xffdf12+row.bytes)) :
    let mid:=(lo+hi)/2
    let t:=addressState sg s
    Steps (image sg) s 5 (addressResult sg).cycles t ∧ t.pc=pcOf sg ∧ t.getReg .x16=.ofNat 64 mid ∧
      t.getReg .x7=.ofNat 64 (mid*row.bits) ∧ t.getReg .x29=locationAt sg (CdfRom.lowOff sg row mid) ∧
      (∀ a,t.getMem a=s.getMem a) ∧ RegsPreserved [.x7,.x16,.x29] s t := by
  let mid:=(lo+hi)/2
  have one : BinOp.eval (.w .srl) (s.getReg .x26+s.getReg .x19) 1#64=.ofNat 64 mid := by
    rw [hs,ls,←BitVec.ofNat_add]
    simpa only [mid,Nat.add_comm hi lo,pow_one] using Verify.PathMath.srlw (hi+lo) 1 bounds (by decide)
  have product : BinOp.eval (.w .srl) (s.getReg .x26+s.getReg .x19) 1#64*s.getReg .x23
      =.ofNat 64 (mid*row.bits) := by rw [one,bits,BitVec.ofNat_mul]
  have address : s.getReg .x25 + BinOp.eval (.w .srl)
      (BinOp.eval (.w .srl) (s.getReg .x26+s.getReg .x19) 1#64*s.getReg .x23) 3#64
       =locationAt sg (CdfRom.lowOff sg row mid) := by
    rw [product,Verify.PathMath.srlw (mid*row.bits) 3 prodBound (by decide),pointer]
    simp only [locationAt,CdfRom.lowOff,BitVec.ofNat_add,BitVec.add_assoc,show 2^3=8 from rfl]
  refine ⟨address_run sg s pc,?_,?_,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · cases sg <;>exact one
  · cases sg <;>exact product
  · cases sg <;>exact address
  · cases sg <;>exact fun _=>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=addressVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=addressSignSym.res.st) (by decide) s _
#print axioms setup
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv F5_2871.Machine.CommonSub RomParams
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def pair (s : MachineState) := ((s.getReg .x31) <<< 8) ||| s.getReg .x29
def residue (s : MachineState) : Word :=
  BinOp.eval (.w .srl) (pair s) (s.getReg .x7 &&& 7#64) &&& s.getReg .x24

theorem data_value (s : MachineState) (bits off : Nat) (width : bits<16) (offSmall : off<2^64)
    (lo : (s.getReg .x29).toNat<256) (hi : (s.getReg .x31).toNat<256)
    (bit : s.getReg .x7=.ofNat 64 off) (mask : s.getReg .x24=.ofNat 64 (2^bits-1)) :
    (residue s).toNat =
    (((s.getReg .x29).toNat+256*(s.getReg .x31).toNat) >>> (off%8))%2^bits := by
  let a:=(s.getReg .x29).toNat
  let b:=(s.getReg .x31).toNat
  have pair_eq : pair s=.ofNat 64 (a+b*256) := by
    unfold pair
    rw [BitVec.or_comm]
    let x:=s.getReg .x29
    let y:=s.getReg .x31
    have xeq : x=BitVec.ofNat 64 a := BitVec.eq_of_toNat_eq (by simp [x,a])
    have yeq : y=BitVec.ofNat 64 b := BitVec.eq_of_toNat_eq (by simp [y,b])
    change x ||| (y <<< (8 : Nat)) = _
    rw [xeq,yeq]
    apply bv_or_shift_eq_add (k:=8) (a:=a) (b:=b) lo (by decide)
    change b*256<2^64; dsimp [b];omega
  have shift : s.getReg .x7 &&& 7#64=.ofNat 64 (off%8) := by
    apply BitVec.eq_of_toNat_eq
    rw [bit,show (7#64)=BitVec.ofNat 64 (2^3-1) by rfl,bv_and_mask_toNat _ _ (by decide)]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt offSmall]
    omega
  have small : a+b*256<2^31 := by dsimp [a,b];omega
  have limit : (a+b*256)/2^(off%8)<2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans small (by decide))
  rw [residue,mask,bv_and_mask_toNat _ _ (by omega),pair_eq,shift,Verify.PathMath.srlw _ _ small (by omega)]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit,Nat.shiftRight_eq_div_pow,a,b,Nat.mul_comm 256]

theorem extract (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33cc) :
    let t:=extractState sg s
    Steps (image sg) s 6 6 t ∧ t.getReg .x7=residue s ∧
      t.pc=(if (s.getReg .x27).toNat≤(residue s).toNat then atPC sg 0x33ec else atPC sg 0x33e4) ∧
      (∀ a,t.getMem a=s.getMem a) ∧ RegsPreserved [.x7,.x29,.x31] s t := by
  refine ⟨(ordinary_costs sg).2.2.1 ▸ extract_run sg s pc,?_,?_,?_,?_⟩
  · cases sg <;>rfl
  · have eq : (if !BitVec.ult (residue s) (s.getReg .x27) then atPC sg 0x33ec else atPC sg 0x33e4)=
          (if (s.getReg .x27).toNat≤(residue s).toNat then atPC sg 0x33ec else atPC sg 0x33e4) := by
      by_cases yes : (s.getReg .x27).toNat≤(residue s).toNat
      · have val : BitVec.ult (residue s) (s.getReg .x27)=false := decide_eq_false (Nat.not_lt_of_ge yes)
        simp only [val,Bool.not_false,if_true,yes]
      · have val : BitVec.ult (residue s) (s.getReg .x27)=true := decide_eq_true (Nat.lt_of_not_ge yes)
        simp only [val,Bool.not_true,Bool.false_eq_true,if_false,yes]
    cases sg <;>exact eq
  · cases sg <;>exact fun _=>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=extractVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=extractSignSym.res.st) (by decide) s _
#print axioms data_value
#print axioms extract
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

theorem loaded_mem {sg : Bool} {s t : MachineState} (ro : Loaded sg s)
    (keep : ∀ a,t.getMem a=s.getMem a) : Loaded sg t := by
  intro i hi
  change t.getByte _=_
  rw [MachineState.getByte,keep]
  exact ro i hi

abbrev bytesState (s : MachineState) := readLow (readHigh s (s.getReg .x29)) (s.getReg .x29)
theorem bytes_frame (s : MachineState) : RegsPreserved [.x29,.x31] s (bytesState s) ∧
    (∀ a,(bytesState s).getMem a=s.getMem a) ∧
    ((bytesState s).getReg .x29).toNat<256 ∧ ((bytesState s).getReg .x31).toNat<256 := by
  have byteSmall (b : BitVec 8) : (b.zeroExtend 64).toNat<256 := by
    change (b.setWidth 64).toNat<256
    have := b.isLt
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
    exact this
  refine ⟨?_,fun _=>rfl,byteSmall _,byteSmall _⟩
  intro r hr
  cases r <;> (first | rfl | simp at hr)

structure Env (sg : Bool) (row : CdfRom.Row) (target lo hi : Nat) (s : MachineState) : Prop where
  low : s.getReg .x19=.ofNat 64 lo
  high : s.getReg .x26=.ofNat 64 hi
  width : s.getReg .x23=.ofNat 64 row.bits
  mask : s.getReg .x24=.ofNat 64 (2^row.bits-1)
  pointer : s.getReg .x25=locationAt sg (offsetOf sg 0xffdf0c 0xffdf12+row.bytes)
  needle : s.getReg .x27=.ofNat 64 target
  rom : Loaded sg s

abbrev testState (sg : Bool) (s : MachineState) := extractState sg (bytesState (addressState sg s))

theorem test (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33b0) (row : CdfRom.Row)
    (target lo hi : Nat) (env : Env sg row target lo hi s)
    (keyBound : target<2^64) (bounds : hi+lo<2^31) (prodBound : ((lo+hi)/2)*row.bits<2^31)
    (bitsBound : row.bits<16) (room : CdfRom.lowOff sg row ((lo+hi)/2)+1<sizeFor sg) :
    let mid:=(lo+hi)/2
    let t:=testState sg s
    Steps (image sg) s 13 ((addressResult sg).cycles+8) t ∧
    t.pc=(if target≤CdfRom.lowAt sg row mid then atPC sg 0x33ec else atPC sg 0x33e4) ∧
    t.getReg .x16=.ofNat 64 mid ∧ (t.getReg .x7).toNat=CdfRom.lowAt sg row mid ∧
    RegsPreserved [.x7,.x16,.x29,.x31] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let mid:=(lo+hi)/2
  obtain ⟨first,rpc,regMid,offset,adr,memA,regA⟩:=setup sg s pc row lo hi env.low env.high bounds prodBound env.width env.pointer
  let a:=addressState sg s
  obtain ⟨reads,bpc,word⟩:=read sg a rpc (loaded_mem env.rom memA) row mid room adr
  let b:=bytesState a
  obtain ⟨regB,memB,xSmall,ySmall⟩:=bytes_frame a
  have ep : b.pc=atPC sg 0x33cc := bpc.trans (by cases sg <;>rfl)
  obtain ⟨ex,value,where',memE,regE⟩:=extract sg b ep
  have rs7 : b.getReg .x7=.ofNat 64 (mid*row.bits) := (regB _ (by decide)).trans offset
  have rs24 : b.getReg .x24=.ofNat 64 (2^row.bits-1) := (regB _ (by decide)).trans ((regA _ (by decide)).trans env.mask)
  have rs27 : (b.getReg .x27).toNat=target := by
    rw [(regB .x27 (by decide)),(regA .x27 (by decide)),env.needle,BitVec.toNat_ofNat,Nat.mod_eq_of_lt keyBound]
  have val := (data_value b row.bits (mid*row.bits) bitsBound (lt_trans prodBound (by decide)) xSmall ySmall rs7 rs24).trans word
  refine ⟨?_,?_,(regE _ (by decide)).trans ((regB _ (by decide)).trans regMid),?_,?_,fun i=>(memE i).trans ((memB i).trans (memA i))⟩
  · exact first.trans (reads.trans ex)
  · simpa only [rs27,val] using where'
  · exact (congrArg BitVec.toNat value).trans val
  · have pre : RegsPreserved [.x7,.x16,.x29,.x31] s b := regA.trans regB (by decide) (by decide)
    exact pre.trans regE (by decide) (by decide)

#print axioms test
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev clobbers : List Reg := [.x7,.x16,.x19,.x26,.x29,.x31]

theorem Env.update {sg : Bool} {row : CdfRom.Row} {target l h lo hi : Nat} {s t : MachineState}
    (env : Env sg row target l h s) (low : t.getReg .x19=.ofNat 64 lo)
    (high : t.getReg .x26=.ofNat 64 hi) (registers : RegsPreserved clobbers s t)
    (memory : ∀ a,t.getMem a=s.getMem a) : Env sg row target lo hi t :=
  ⟨low,high,(registers _ (by decide)).trans env.width,(registers _ (by decide)).trans env.mask,
   (registers _ (by decide)).trans env.pointer,(registers _ (by decide)).trans env.needle,loaded_mem env.rom memory⟩

theorem add_one (m : Nat) (sm : m+1<2^31) :
    BinOp.eval (.w .add) (.ofNat 64 m) 1#64=.ofNat 64 (m+1) := by
  change (((BitVec.ofNat 64 m).truncate 32+(1#64).truncate 32).signExtend 64)=_
  have eq : ((BitVec.ofNat 64 m).truncate 32+(1#64).truncate 32)=BitVec.ofNat 32 (m+1) := by
    apply BitVec.eq_of_toNat_eq
    have e32 : m<2^32:=by omega
    have e64 : m<2^64:=by omega
    change (((BitVec.ofNat 64 m).setWidth 32).toNat+1)%2^32=_
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt e64,Nat.mod_eq_of_lt e32,BitVec.toNat_ofNat]
  rw [eq]
  have small : m+1<2^32 := by omega
  have large : m+1<2^64 := by omega
  have ms : (BitVec.ofNat 32 (m+1)).msb=false := by
    simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact decide_eq_false (Nat.not_le.mpr sm)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt large,Nat.add_zero]

def nextBounds (sg : Bool) (row : CdfRom.Row) (target lo hi : Nat) : Nat×Nat :=
  let m:=(lo+hi)/2
  if target≤CdfRom.lowAt sg row m then (lo,m) else (m+1,hi)

theorem one (sg : Bool) (s : MachineState) (pc : s.pc = atPC sg 0x33b0) (row : CdfRom.Row)
    (target lo hi : Nat) (env : Env sg row target lo hi s)
    (inside : lo<hi) (keyBound : target<2^64) (bounds : hi+lo<2^31) (prodBound : ((lo+hi)/2)*row.bits<2^31)
    (bitsBound : row.bits<16) (room : CdfRom.lowOff sg row ((lo+hi)/2)+1<sizeFor sg) :
    ∃ (t : MachineState) (k c : Nat), Steps (image sg) s k c t ∧ k≤c ∧ c≤20 ∧ t.pc=atPC sg 0x33ac ∧
      Env sg row target (nextBounds sg row target lo hi).1 (nextBounds sg row target lo hi).2 t ∧
      RegsPreserved clobbers s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let m:=(lo+hi)/2
  obtain ⟨path,pc',mid,res,reg,mem⟩:=test sg s pc row target lo hi env keyBound bounds prodBound bitsBound room
  let u:=testState sg s
  have needle : (u.getReg .x27).toNat=target := by
    rw [reg .x27 (by decide),env.needle,BitVec.toNat_ofNat,Nat.mod_eq_of_lt keyBound]
  have cycles := (ordinary_costs sg).2.1
  have least : 5≤(addressResult sg).cycles := by cases sg <;> decide
  by_cases hit : target≤CdfRom.lowAt sg row ((lo+hi)/2)
  · have yes : (u.getReg .x27).toNat≤(u.getReg .x7).toNat := by rw [needle,res];exact hit
    obtain ⟨go,endpc,hi',live,ram⟩:=upper sg u (by simpa only [if_pos hit] using pc') yes
    have kept : RegsPreserved clobbers s (setHighState sg u) := reg.trans live (by decide) (by decide)
    have memory := fun a=>(ram a).trans (mem a)
    have env' := env.update ((live _ (by decide)).trans ((reg _ (by decide)).trans env.low)) (hi'.trans mid) kept memory
    exact ⟨_,_,_,path.trans go,by omega,by omega,endpc,by simpa only [nextBounds,if_pos hit] using env',kept,memory⟩
  · have no : (u.getReg .x7).toNat<(u.getReg .x27).toNat := by rw [needle,res];exact Nat.lt_of_not_ge hit
    obtain ⟨go,endpc,lo',live,ram⟩:=lower sg u (by simpa only [if_neg hit] using pc') no
    have kept : RegsPreserved clobbers s _ := reg.trans live (by decide) (by decide)
    have memory := fun a=>(ram a).trans (mem a)
    have small : m+1<2^31 := by dsimp [m];omega
    have low : (setLowState sg (jumpLowState sg (lessState sg u))).getReg .x19=.ofNat 64 (m+1) := by rw [lo',mid,add_one m small]
    have env' := env.update low ((live _ (by decide)).trans ((reg _ (by decide)).trans env.high)) kept memory
    exact ⟨_,_,_,path.trans go,by omega,by omega,endpc,by simpa only [nextBounds,if_neg hit] using env',kept,memory⟩
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem loop (sg : Bool) (row : CdfRom.Row) (target limit : Nat) (keyBound : target<2^64)
    (bounds : 2*limit<2^31) (prodBound : ∀ i<limit,i*row.bits<2^31)
    (bitsBound : row.bits<16) (room : ∀i<limit,CdfRom.lowOff sg row i+1<sizeFor sg)
    (fuel lo hi : Nat) (hlo : lo≤hi) (hhi : hi≤limit) (sz : hi-lo<2^fuel)
    (s : MachineState) (pc:s.pc=atPC sg 0x33ac) (env:Env sg row target lo hi s) :
    ∃ (t : MachineState) (k c : Nat), Steps (image sg) s k c t ∧ k≤c ∧ c≤21*fuel+1 ∧
      t.pc=atPC sg 0x33fc ∧
      Env sg row target (CdfRom.find sg row target fuel lo hi) (CdfRom.find sg row target fuel lo hi) t ∧
      RegsPreserved clobbers s t ∧ ∀a,t.getMem a=s.getMem a := by
  induction fuel generalizing lo hi s with
  | zero=>
    have h:hi=lo:=by simp at sz;omega
    subst hi
    obtain ⟨step,branch,regs,ram⟩:=check_bounds sg s pc
    have act : (s.getReg .x19).toNat=(s.getReg .x26).toNat := congrArg BitVec.toNat (env.low.trans env.high.symm)
    have endpc : (checkState sg s).pc=atPC sg 0x33fc:=by rw [branch,act,if_neg (Nat.lt_irrefl _)]
    exact ⟨_,_,_,step,by decide,by decide,endpc,env.update ((regs _).trans env.low) ((regs _).trans env.high) (fun r _=>regs r) ram,fun r _=>regs r,ram⟩
  | succ f ih=>
    obtain ⟨step,branch,regs,ram⟩:=check_bounds sg s pc
    have lval : (s.getReg .x19).toNat=lo := by rw [env.low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hval : (s.getReg .x26).toNat=hi := by rw [env.high,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [lval,hval] at branch
    have kept : RegsPreserved clobbers s (checkState sg s) := fun r _=>regs r
    have env' := env.update ((regs _).trans env.low) ((regs _).trans env.high) kept ram
    by_cases active:lo<hi
    · let m:=(lo+hi)/2
      have inside:m<limit:=by dsimp[m];omega
      rw [if_pos active] at branch
      obtain ⟨u,n,d,body,cheap,maxC,back,bounds',live,mem⟩:=one sg _ branch row target lo hi env' active keyBound
        (by omega) (prodBound m inside) bitsBound (room m inside)
      let b:=nextBounds sg row target lo hi
      have half : lo≤b.1 ∧ b.1≤b.2 ∧ b.2≤hi ∧ b.2-b.1<2^f := by
        dsimp only [b,nextBounds];rw [pow_succ] at sz
        split <;> dsimp only <;> omega
      obtain ⟨t,n',d',tail,cheap',maxC',endpc,env'',live',mem'⟩:=ih b.1 b.2 half.2.1 (by omega) half.2.2.2 u back bounds'
      have targetEq : CdfRom.find sg row target (f+1) lo hi=CdfRom.find sg row target f b.1 b.2 := by
        simp only [CdfRom.find,if_pos active,b,nextBounds];split <;>rfl
      refine ⟨_,_,_,step.trans (body.trans tail),by omega,by omega,endpc,by rwa [targetEq],?_,fun a=>(mem' a).trans ((mem a).trans (ram a))⟩
      have toBody : RegsPreserved clobbers s u := kept.trans live (by decide) (by decide)
      exact toBody.trans live' (by decide) (by decide)
    · have h:hi=lo:=by omega
      rw [if_neg active] at branch
      have value : CdfRom.find sg row target (f+1) lo hi=lo:=by simp only [CdfRom.find,if_neg active]
      exact ⟨_,_,_,step,by decide,by omega,branch,by rw [value];exact h ▸ env',kept,ram⟩

#print axioms loop
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

/-- The nonempty directory interval's first iteration is entered below the backedge test. -/
theorem first (sg : Bool) (row : CdfRom.Row) (target limit : Nat) (keyBound : target<2^64)
    (bounds : 2*limit<2^31) (prodBound : ∀ i<limit,i*row.bits<2^31)
    (bitsBound : row.bits<16) (room : ∀i<limit,CdfRom.lowOff sg row i+1<sizeFor sg)
    (lo hi : Nat) (active : lo<hi) (hhi : hi≤limit) (span : hi-lo≤27)
    (s : MachineState) (pc:s.pc=atPC sg 0x33b0) (env:Env sg row target lo hi s) :
    ∃ (t : MachineState) (k c : Nat), Steps (image sg) s k c t ∧ k≤c ∧ c≤105 ∧
      t.pc=atPC sg 0x33fc ∧
      Env sg row target (CdfRom.find sg row target 5 lo hi) (CdfRom.find sg row target 5 lo hi) t ∧
      RegsPreserved clobbers s t ∧ ∀a,t.getMem a=s.getMem a := by
  let m:=(lo+hi)/2
  have inside:m<limit:=by dsimp[m];omega
  obtain ⟨u,n,d,body,cheap,maxC,back,bounds',live,mem⟩:=one sg s pc row target lo hi env active keyBound
    (by omega) (prodBound m inside) bitsBound (room m inside)
  let b:=nextBounds sg row target lo hi
  have half : lo≤b.1 ∧ b.1≤b.2 ∧ b.2≤hi ∧ b.2-b.1<2^4 := by
    dsimp only [b,nextBounds];split <;> dsimp only <;> omega
  obtain ⟨t,n',d',tail,cheap',maxC',endpc,env'',live',mem'⟩:=loop sg row target limit keyBound bounds prodBound bitsBound room
    4 b.1 b.2 half.2.1 (by omega) half.2.2.2 u back bounds'
  have targetEq : CdfRom.find sg row target 5 lo hi=CdfRom.find sg row target 4 b.1 b.2 := by
    rw [CdfRom.find,if_pos active];dsimp only [b,nextBounds];split <;>rfl
  exact ⟨_,_,_,body.trans tail,by omega,by omega,endpc,by rwa [targetEq],live.trans live' (by decide) (by decide),fun a=>(mem' a).trans (mem a)⟩
#print axioms first
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CdfProbe
end
