import ShrincsGolfCandidate.Caps2833.Forest.SuffixCode
import ShrincsGolfCandidate.Caps2833.Forest.CdfSetup
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsW
import ShrincsGolfCandidate.Caps2833.Forest.CdfProbe
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXD
import ShrincsGolfCandidate.Caps2833.Cdf.WidthCommon
import ShrincsGolfCandidate.Caps2833.Forest.RowMask
import ShrincsGolfCandidate.Caps2833.Cdf.HeaderAfter

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev written : List Reg := [.x1,.x7,.x8,.x16,.x19,.x22,.x25,.x31]
structure DigitEnv (sg : Bool) (shape : Fin 6) (col weight fuel d idx : Nat) (s : MachineState) : Prop where
  rom : Loaded sg s
  shapeReg : s.getReg .x27=.ofNat 64 (190*shape.val)
  colReg : s.getReg .x29=.ofNat 64 (38*col)
  weightReg : s.getReg .x25=.ofNat 64 weight
  digitPre : s.getReg .x1+1#64=.ofNat 64 d
  negDigit : s.getReg .x7= -BitVec.ofNat 64 d
  left : s.getReg .x16=.ofNat 64 fuel
  maxDigit : s.getReg .x31=.ofNat 64 (d+fuel)
  index : s.getReg .x22=.ofNat 64 idx

/-- All sixteen instructions up to and including the candidate bucket branch. -/
theorem probe (sg : Bool) (shape : Fin 6) (col weight fuel d idx : Nat) (hc:col<5) (hw:weight<19)
    (can:d+(fuel+1)≤weight) (ix:idx<2^31) (s:MachineState) (pc:s.pc=atPC sg 0x3480)
    (e:DigitEnv sg shape col weight (fuel+1) d idx s) :
    let bucket:=Suffix.suffix shape col (weight-d)
    ∃ t,Steps (image sg) s 16 16 t ∧
       t.pc=(if idx<bucket then atPC sg 0x34c0 else atPC sg 0x3480) ∧
       t.getReg .x1=BitVec.ofNat 64 d ∧ t.getReg .x19=BitVec.ofNat 64 idx ∧
       (bucket ≤ idx → DigitEnv sg shape col weight fuel (d+1) (idx-bucket) t) ∧
       RegsPreserved [.x1,.x7,.x8,.x16,.x19,.x22] s t ∧ ∀a,t.getMem a=s.getMem a := by
  let a:=guardCapState sg s
  obtain ⟨stepA,pcA,saved,fA,mA⟩:=limit_test sg s pc
  have pos : s.getReg .x16≠0#64:=by
    intro z
    have q:=congrArg BitVec.toNat (e.left.symm.trans z)
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : fuel+1<2^64)] at q
    change fuel+1=0 at q
    omega
  rw [if_neg pos] at pcA
  have amount:a.getReg .x25+a.getReg .x7=.ofNat 64 (weight-d):=by
    rw [fA _ (by decide),fA _ (by decide),e.weightReg,e.negDigit,←sub_eq_add_neg]
    exact subnat weight d (by omega)
  let b:=addressState sg a
  obtain ⟨stepB,pcB,addr,fB,mB⟩:=index_address sg a pcA shape col (weight-d) (by omega)
    ((fA _ (by decide)).trans e.shapeReg) ((fA _ (by decide)).trans e.colReg) amount
  let c:=loadState b
  obtain ⟨stepC,pcC,value,fC,mC⟩:=load sg b pcB (loaded_mem (loaded_mem e.rom mA) mB) shape col (weight-d) hc (by omega) addr
  let t:=decideBucketState sg c
  obtain ⟨stepD,pcD,num,count,advance,negate,fD,mD⟩:=compare sg c pcC
  have pair:RegsPreserved [.x8,.x19,.x22] s b:=fA.trans fB (by decide) (by decide)
  have prior:RegsPreserved [.x8,.x19,.x22] s c:=pair.trans fC (by decide) (by decide)
  have regs:RegsPreserved [.x1,.x7,.x8,.x16,.x19,.x22] s t:=prior.trans fD (by decide) (by decide)
  have ram:∀x,t.getMem x=s.getMem x:=fun x=>(mD x).trans ((mC x).trans ((mB x).trans (mA x)))
  have ix19:c.getReg .x19=.ofNat 64 idx:=(fC _ (by decide)).trans ((fB _ (by decide)).trans (saved.trans e.index))
  have natural:(c.getReg .x19).toNat=idx:=by rw [ix19,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have stepVal:t.getReg .x1=.ofNat 64 d:=by rw [advance,prior _ (by decide),e.digitPre]
  refine ⟨t,stepA.trans (stepB.trans (stepC.trans stepD)),?_,stepVal,(fD _ (by decide)).trans ix19,?_,regs,ram⟩
  · rw [pcD,value,natural]
    by_cases h:idx<Suffix.suffix shape col (weight-d)
    · rw [if_pos h,if_neg (Nat.not_le.mpr h)]
    · rw [if_neg h,if_pos (Nat.le_of_not_gt h)]
  · intro le
    refine ⟨loaded_mem e.rom ram,(regs _ (by decide)).trans e.shapeReg,(regs _ (by decide)).trans e.colReg,
      (regs _ (by decide)).trans e.weightReg,?_,?_,?_,?_,?_⟩
    · rw [stepVal,BitVec.ofNat_add]
    · rw [negate,prior _ (by decide),e.negDigit]
      rw [BitVec.ofNat_add]
      exact (neg_add (BitVec.ofNat 64 d) (1#64)).symm
    · rw [count,prior _ (by decide),e.left]
      rw [BitVec.ofNat_add,add_assoc]
      exact add_zero _
    · rw [regs _ (by decide),e.maxDigit,show d+(fuel+1)=(d+1)+fuel by omega]
    · rw [num,ix19,natword _ _ value]
      exact subw _ _ le ix
#print axioms probe
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192

theorem take_digit (sg : Bool) (shape : Fin 6) (col weight : Nat) (hc:col<5) (hw:weight<19)
    (fuel d idx : Nat) (can:d+fuel≤weight) (ix:idx<2^31) (s:MachineState) (pc:s.pc=atPC sg 0x3480)
    (env:DigitEnv sg shape col weight fuel d idx s) :
    let choice:=take (suffix shape col) weight fuel d idx
    let charge:=16*takeReads (suffix shape col) weight fuel d idx+3
    ∃ t,Steps (image sg) s charge charge t ∧ t.pc=atPC sg 0x342c ∧
       t.getReg .x31=BitVec.ofNat 64 choice.1 ∧ t.getReg .x19=BitVec.ofNat 64 choice.2 ∧
       t.getReg .x25=BitVec.ofNat 64 (weight-choice.1) ∧ RegsPreserved written s t ∧ ∀a,t.getMem a=s.getMem a := by
  dsimp only
  induction fuel generalizing d idx s with
  | zero=>
    obtain ⟨step,branch,saved,regs,ram⟩:=limit_test sg s pc
    have z:s.getReg .x16=0#64:=env.left
    rw [if_pos z] at branch
    obtain ⟨stop,done,after,regs',ram'⟩:=choose_limit sg _ branch
    have cap':(guardCapState sg s).getReg .x31=.ofNat 64 d:=(regs _ (by decide)).trans env.maxDigit
    exact ⟨_,step.trans stop,done,(regs' _ (by decide)).trans cap',(regs' _ (by decide)).trans (saved.trans env.index),
      by rw [after,cap',regs _ (by decide),env.weightReg];exact subw _ _ (by omega) (by omega),
      regs.trans regs' (by decide) (by decide),fun a=>(ram' a).trans (ram a)⟩
  | succ fuel ih=>
    obtain ⟨u,first,where_,digit,index,next,regs,ram⟩:=probe sg shape col weight fuel d idx hc hw can ix s pc env
    by_cases found:idx<suffix shape col (weight-d)
    · rw [if_pos found] at where_
      obtain ⟨last,done,out,newWeight,regs',ram'⟩:=choose_here sg u where_
      simp only [take,takeReads,if_pos found]
      exact ⟨_,first.trans last,done,out.trans digit,(regs' _ (by decide)).trans index,
        by rw [newWeight,digit,regs _ (by decide),env.weightReg];exact subw _ _ (by omega) (by omega),
        regs.trans regs' (by decide) (by decide),fun a=>(ram' a).trans (ram a)⟩
    · rw [if_neg found] at where_
      obtain ⟨t,run,done,out,which,newWeight,regs',ram'⟩:=ih (d+1) (idx-suffix shape col (weight-d))
        (by omega) (by omega) u where_ (next (Nat.le_of_not_gt found))
      simp only [take,takeReads,if_neg found]
      have charge : ∀n:Nat,16*(1+n)+3=16+(16*n+3):=by intro n;omega
      rw [charge]
      exact ⟨_,first.trans run,done,out,which,newWeight,regs.trans regs' (by decide) (by decide),fun a=>(ram' a).trans (ram a)⟩
#print axioms take_digit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev columnRegs : List Reg := [.x1,.x7,.x8,.x16,.x19,.x22,.x25,.x29,.x31]
theorem column (sg:Bool) (shape:Fin 6) (col weight idx cap:Nat) (hc:col<5) (hw:weight<19) (ix:idx<2^31)
    (s:MachineState) (pc:s.pc=atPC sg 0x346c) (rom:Loaded sg s) (sh:s.getReg .x27=.ofNat 64 (190*shape.val))
    (c:s.getReg .x24=.ofNat 64 col) (w:s.getReg .x25=.ofNat 64 weight) (k:s.getReg .x19=.ofNat 64 idx)
    (stop:s.getReg .x31=.ofNat 64 (min cap weight)) (size:s.getReg .x20=38#64) :
    let fuel:=min cap weight
    let v:=take (suffix shape col) weight fuel 0 idx
    let cost:=16*takeReads (suffix shape col) weight fuel 0 idx+3
    ∃ t,Steps (image sg) s (5+cost) (8+cost) t ∧ t.pc=atPC sg 0x342c ∧ t.getReg .x31=.ofNat 64 v.1 ∧
      t.getReg .x19=.ofNat 64 v.2 ∧ t.getReg .x25=.ofNat 64 (weight-v.1) ∧
      RegsPreserved columnRegs s t ∧ ∀a,t.getMem a=s.getMem a :=by
  obtain ⟨step,entry,zero,neg,mul,left,rank,regs,ram⟩:=begin_fields sg s pc
  let u:=beginState sg s
  have offset:u.getReg .x29=.ofNat 64 (38*col):=by
    rw [mul,c,size,Nat.mul_comm 38 col,BitVec.ofNat_mul]
  have env:DigitEnv sg shape col weight (min cap weight) 0 idx u:=
    ⟨loaded_mem rom ram,(regs _ (by decide)).trans sh,offset,(regs _ (by decide)).trans w,
      by rw [neg];decide,by rw [zero];decide,left.trans stop,by simpa only [Nat.zero_add] using (regs _ (by decide)).trans stop,rank.trans k⟩
  obtain ⟨t,run,final,digit,index,weight',reg',mem⟩:=take_digit sg shape col weight hc hw _ 0 idx (by omega) ix u entry env
  exact ⟨t,step.trans run,final,digit,index,weight',regs.trans reg' (by decide) (by decide),fun a=>(mem a).trans (ram a)⟩
#print axioms column
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SuffixSteps
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure Env (s:MachineState) (r:Bool) (j:Fin 12) (c w i:Nat) : Prop where
  row : s.getReg .x12=.ofNat 64 j.val
  shape : s.getReg .x23=.ofNat 64 (RomParams.shape r j)
  plane : s.getReg .x27=.ofNat 64 (190*RomParams.shape r j)
  col : s.getReg .x24=.ofNat 64 c
  mass : s.getReg .x25=.ofNat 64 w
  index : s.getReg .x19=.ofNat 64 i
  len : s.getReg .x26=.ofNat 64 (columnCount j)
  stride : s.getReg .x20=38#64

abbrev changes : List Reg := [.x1,.x7,.x8,.x16,.x19,.x22,.x24,.x25,.x29,.x31]
def capAt (r:Bool) (j:Fin 12) (c:Nat):Nat:=((rowCaps r j)[c]?).getD 0

theorem one (sg r:Bool) (j:Fin 12) (c:Fin 5) (w i:Nat) (hw:w<19) (hi:i<2^31)
    (s:MachineState) (pc:s.pc=atPC sg 0x3448) (rom:Loaded sg s) (env:Env s r j c.val w i)
    (ok:accessValid (destination s j c) 1=true) :
    let read:=suffix (RomParams.shape r j) c
    let best:=min (capAt r j c) w
    let v:=take read w best 0 i
    let n:=takeReads read w best 0 i
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤27+16*n ∧
      t.pc=(if c.val+1=columnCount j then atPC sg 0x34cc else atPC sg 0x3448) ∧
      Env t r j (c.val+1) (w-v.1) v.2 ∧ RegsPreserved changes s t ∧
      (∀ a,t.getByte a=if a=destination s j c then BitVec.ofNat 8 v.1 else s.getByte a) ∧
      t.getReg .x16=destination s j 0 :=by
  dsimp only
  let sh:=RomParams.shape r j
  let cap:=capAt r j c
  let p:=take (suffix sh c) w (min cap w) 0 i
  let n:=takeReads (suffix sh c) w (min cap w) 0 i
  have shapeBound:∀(r:Bool)(j:Fin 12),RomParams.shape r j<6:=by decide +kernel
  obtain ⟨a,k,run,small,ac,top,areg,amem⟩:=limit sg r j c w hw s pc rom env.shape env.col env.mass
  obtain ⟨b,body,bc,out,idx,left,breg,bmem⟩:=SuffixSteps.column sg ⟨sh,shapeBound r j⟩ c w i cap c.isLt hw hi a ac
    (loaded_mem rom amem) ((areg _ (by decide)).trans env.plane) ((areg _ (by decide)).trans env.col)
    ((areg _ (by decide)).trans env.mass) ((areg _ (by decide)).trans env.index) top ((areg _ (by decide)).trans env.stride)
  have both:RegsPreserved SuffixSteps.columnRegs s b:=areg.trans breg (by decide) (by decide)
  have baddr:destination b j c=destination s j c:=by unfold destination;rw [both _ (by decide)]
  have l:columnCount j≤5:=by unfold columnCount;split <;> decide
  obtain ⟨t,store,tc,inc,creg,bytes,base⟩:=digit_store sg b bc j c (columnCount j) c.isLt l
    ((both _ (by decide)).trans env.row) ((both _ (by decide)).trans env.col) ((both _ (by decide)).trans env.len) (baddr ▸ ok)
  have frame:RegsPreserved changes s t:=both.trans creg (by decide) (by decide)
  refine ⟨t,_,_,(run.trans body).trans store,?_,?_,tc,?_,frame,?_,?_⟩
  · change k+(5+(16*n+3))+7≤k+(8+(16*n+3))+7;omega
  · change k+(8+(16*n+3))+7≤27+16*n;omega
  · exact ⟨(frame _ (by decide)).trans env.row,(frame _ (by decide)).trans env.shape,
      (frame _ (by decide)).trans env.plane,inc,(creg _ (by decide)).trans left,(creg _ (by decide)).trans idx,
      (frame _ (by decide)).trans env.len,(frame _ (by decide)).trans env.stride⟩
  · intro addr
    rw [bytes,baddr,out,bytes_same bmem,bytes_same amem]
    split
    · apply BitVec.eq_of_toNat_eq
      change ((p.1%2^64)%2^8)=p.1%2^8
      omega
    · rfl
  · rw [base,destination,destination,both _ (by decide)]
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure Area (sg:Bool) (s:MachineState) (j:Fin 12) : Prop where
  writable : ∀ c:Fin 5,accessValid (destination s j c) 1=true
  separate : ∀ (c:Fin 5) (k:Nat),k<sizeFor sg → locationAt sg k≠destination s j c

theorem area_reg {sg:Bool} {s t:MachineState} {j:Fin 12} (area:Area sg s j) (eq:t.getReg .x11=s.getReg .x11) :
    Area sg t j :=by
  constructor
  · intro c;simpa only [destination,eq] using area.writable c
  · intro c k hk;simpa only [destination,eq] using area.separate c k hk

theorem dest_ne (s:MachineState) (j:Fin 12) (c d:Nat) (hc:c≤5) (hd:d≤5) (ne:c≠d) :
    destination s j c≠destination s j d :=by
  intro eq
  have v:BitVec.ofNat 64 (5*j.val+c)=.ofNat 64 (5*j.val+d):=add_left_cancel eq
  have n:=congrArg BitVec.toNat v
  have hj:=j.isLt
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega:5*j.val+c<2^64),
    Nat.mod_eq_of_lt (by omega:5*j.val+d<2^64)] at n
  omega

theorem take_index (f:Nat→Nat) (w fuel d i:Nat) : (take f w fuel d i).2 ≤ i := by
  induction fuel generalizing d i with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    simp only [take]
    split
    · exact le_rfl
    · exact (ih _ _).trans (Nat.sub_le ..)

theorem loaded_write {s t:MachineState} {sg:Bool} {j:Fin 12} (ro:Loaded sg s) (area:Area sg s j)
    (c:Fin 5) (v:BitVec 8) (bytes:∀a,t.getByte a=if a=destination s j c then v else s.getByte a) : Loaded sg t :=by
  intro k hk
  change t.getByte (locationAt sg k)=_
  rw [bytes,if_neg (area.separate c k hk)]
  exact ro k hk
#print axioms dest_ne
#print axioms loaded_write
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem lexical_size (r:Bool) (j:Fin 12) : (rowCaps r j).length=columnCount j ∧
    rowWeight j<19 ∧ (Rows.cells r j.val).1<4096 ∧ (rowCaps r j).all (fun n=>decide (n<32))=true :=by
  have check:∀(b:Bool)(i:Fin 12),(rowCaps b i).length=columnCount i ∧ rowWeight i<19 ∧
      (Rows.cells b i.val).1<4096 ∧ (rowCaps b i).all (fun n=>decide (n<32))=true :=by decide +kernel
  exact check r j

def chosen (d:Decoded) (j:Fin 12) := Rows.select (Rows.cells d.route j.val).2 (d.ranks j) 12 0 (Rows.cells d.route j.val).1
theorem chosen_small (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) : chosen d j<2^31 :=by
  have b:=F5Caps2833.Occupancy.active_bound d.route j (CdfRom.rankOfDecoded x d hit j)
  exact lt_trans b ((lexical_size d.route j).2.2.1.trans (by decide))

theorem stored (sg:Bool) (s:MachineState) (ro:Loaded sg s) (x:BitVec 256) (d:Decoded) (hit:decode x=some d)
    (j:Fin 12) (k:Nat) : emitted (suffix (RomParams.shape d.route j)) (rowCaps d.route j) 0 (rowWeight j) (chosen d j) k=d.digits j k :=by
  have all:= (lexical_size d.route j).2.2.2
  rw [emitted_eq _ _ _ _ _ _ (fun n m=>of_decide_eq_true (List.all_eq_true.mp all n m))]
  change (Suffix.packed d.route j.val (chosen d j) >>> (5*k))%32=_
  rw [←word_loaded ro d.route j (chosen d j)]
  exact (digit_of_selection ro x d hit j _ k rfl (packed_eq d.route j)).trans (specification_digit x d hit j k)

theorem padded_zero (sg:Bool) (s:MachineState) (ro:Loaded sg s) (x:BitVec 256) (d:Decoded) (hit:decode x=some d)
    (j:Fin 12) (short:j.val≠5) : d.digits j 4=0 :=by
  rw [←stored sg s ro x d hit j 4]
  have no (l:Nat→Nat→Nat) (cs:List Nat) (c w i k:Nat) (endAt:cs.length≤k) : emitted l cs c w i k=0 :=by
    induction cs generalizing c w i k with
    | nil=>rfl
    | cons hd tail ih=>
      cases k with
      | zero=>simp at endAt
      | succ k=>exact ih _ _ _ _ (by simpa using endAt)
  apply no
  rw [(lexical_size d.route j).1,columnCount,if_neg short]
#print axioms stored
#print axioms padded_zero
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem init_length (sg:Bool) (j:Fin 12) (s:MachineState) (row:s.getReg .x12=.ofNat 64 j.val) :
    (shapeInitState sg s).getReg .x26=.ofNat 64 (columnCount j) :=by
  let length := fun (x:Word)=>(if BitVec.ult (x+0xfffffffffffffffb#64) 1#64 then 1#64 else 0#64)+4#64
  have check:∀i:Fin 12,length (.ofNat 64 i.val)=.ofNat 64 (columnCount i):=by decide +kernel
  have actual : (shapeInitState sg s).getReg .x26=length (s.getReg .x12):=by cases sg <;>rfl
  rw [actual,row]
  exact check j

abbrev startRegs:List Reg:=[.x16,.x23,.x24,.x25,.x26,.x27]

theorem setup (sg r:Bool) (j:Fin 12) (i:Nat) (s:MachineState) (pc:s.pc=atPC sg 0x33fc) (rom:Loaded sg s)
    (base:s.getReg .x9=locationAt sg (shapeOff sg r 0))
    (weights:s.getReg .x18=locationAt sg (wtOff sg 0)) (row:s.getReg .x12=.ofNat 64 j.val)
    (rank:s.getReg .x19=.ofNat 64 i) (stride:s.getReg .x20=38#64) (size:s.getReg .x21=190#64) :
    ∃ t,Steps (image sg) s 11 14 t ∧ t.pc=atPC sg 0x3448 ∧ Env t r j 0 (rowWeight j) i ∧
      RegsPreserved startRegs s t ∧ ∀a,t.getMem a=s.getMem a :=by
  obtain ⟨step,ac,ptr,reg,ram⟩:=shapePtr_run sg s pc
  let a:=shapePtrState sg s
  have addr:∀(b r:Bool) (j:Fin 12),locationAt b (shapeOff b r 0)+.ofNat 64 j.val=locationAt b (shapeOff b r j):=by decide +kernel
  have shapeAddr:a.getReg .x16=locationAt sg (shapeOff sg r j):=by rw[ptr,base,row,addr]
  have bound:∀(sg r:Bool)(j:Fin 12),shapeOff sg r j<sizeFor sg ∧ wtOff sg (RomParams.shape r j)<sizeFor sg:=by decide +kernel
  have aok:accessValid (a.getReg .x16) 1=true:=shapeAddr ▸ byteAccess sg _ (bound sg r j).1
  obtain ⟨load,bc,shval,rr,mm⟩:=RowRead.read sg .shape a ac aok
  let b:=RowRead.next .shape a
  have pres:RegsPreserved startRegs s b:=reg.trans rr (by decide) (by decide)
  have bytereq:(a.getByte (a.getReg .x16)).toNat=(s.getByte (locationAt sg (shapeOff sg r j))).toNat:=by rw[shapeAddr,bytes_same ram]
  obtain ⟨hs,_,hw⟩:=row_loaded rom r j 0
  rw [hs] at hw
  have sh:b.getReg .x23=.ofNat 64 (RomParams.shape r j):=SuffixSteps.natword _ _ (shval.trans (bytereq.trans hs))
  obtain ⟨s2,xc,ptr2,keep,m2⟩:=weightPtr_run sg b bc
  let x:=weightPtrState sg b
  have reg2:RegsPreserved startRegs s x:=pres.trans keep (by decide) (by decide)
  have ram2:∀v,x.getMem v=s.getMem v:=fun v=>(m2 v).trans ((mm v).trans (ram v))
  have weightAt:∀(sg r:Bool) (j:Fin 12),locationAt sg (wtOff sg 0)+.ofNat 64 (RomParams.shape r j)=locationAt sg (wtOff sg (RomParams.shape r j)):=by decide +kernel
  have waddr:x.getReg .x16=locationAt sg (wtOff sg (RomParams.shape r j)):=by rw[ptr2,pres .x18 (by decide),weights,sh,weightAt]
  have wok:accessValid (x.getReg .x16) 1=true:=waddr ▸ byteAccess sg _ (bound sg r j).2
  obtain ⟨wl,yc,number,keep3,m3⟩:=RowRead.read sg .weight x xc wok
  let y:=RowRead.next .weight x
  have mem3:∀v,y.getMem v=s.getMem v:=fun v=>(m3 v).trans (ram2 v)
  have reg3:RegsPreserved startRegs s y:=reg2.trans keep3 (by decide) (by decide)
  have wt:y.getReg .x16=.ofNat 64 (rowWeight j):=by
    apply SuffixSteps.natword
    apply number.trans
    change (x.getByte (x.getReg .x16)).toNat=_
    rw [waddr,bytes_same ram2];exact hw
  obtain ⟨final,tc,c,mass,plane,keep4,m4⟩:=shapeInit_run sg y yc
  have held:RegsPreserved startRegs s (shapeInitState sg y):=reg3.trans keep4 (by decide) (by decide)
  have ys:y.getReg .x23=.ofNat 64 (RomParams.shape r j):=(keep3 _ (by decide)).trans ((keep _ (by decide)).trans sh)
  have mask:∀j:Fin 12,BitVec.ofNat 64 (rowWeight j) &&& 255#64=BitVec.ofNat 64 (rowWeight j):=by decide +kernel
  refine ⟨_,step.trans (load.trans (s2.trans (wl.trans final))),tc,?_,held,fun v=>(m4 v).trans (mem3 v)⟩
  exact ⟨(held _ (by decide)).trans row,(keep4 _ (by decide)).trans ys,
    by rw[plane,ys,reg3 _ (by decide),size,Nat.mul_comm 190,BitVec.ofNat_mul],c,
    by rw[mass,wt,mask],(held _ (by decide)).trans rank,init_length sg j y ((reg3 _ (by decide)).trans row),
    (held _ (by decide)).trans stride⟩
#print axioms setup
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem walk (sg r:Bool) (j:Fin 12) (cs:List Nat) (c w i:Nat) (hw:w<19) (hi:i<2^31)
    (len:c+cs.length=columnCount j) (caps:∀k<cs.length,(cs[k]?).getD 0=capAt r j (c+k))
    (s:MachineState) (pc:s.pc=(if c=columnCount j then atPC sg 0x34cc else atPC sg 0x3448))
    (area:Area sg s j) (rom:Loaded sg s) (env:Env s r j c w i) :
    let lut:=suffix (RomParams.shape r j)
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧
      cyc≤27*cs.length+16*rowReads lut cs c w i ∧ t.pc=atPC sg 0x34cc ∧
      RegsPreserved changes s t ∧ Loaded sg t ∧
      (∀ k<cs.length,t.getByte (destination s j (c+k))=.ofNat 8 (emitted lut cs c w i k)) ∧
      (∀ a,(∀k<cs.length,a≠destination s j (c+k)) → t.getByte a=s.getByte a) ∧
      t.getReg .x16=(if cs=[] then s.getReg .x16 else destination s j 0) :=by
  induction cs generalizing c w i s with
  | nil=>
    have e:c=columnCount j:=by simpa using len
    rw [if_pos e] at pc
    exact ⟨s,0,0,Steps.refl _,Nat.le_refl _,Nat.zero_le _,pc,(fun _ _=>rfl),rom,
      fun k hk=>False.elim (Nat.not_lt_zero k hk),(fun _ _=>rfl),rfl⟩
  | cons cap rest ih=>
    have size:columnCount j≤5:=by unfold columnCount;split <;> decide
    simp only [List.length_cons] at len
    have hc:c<5:=by omega
    let l:=suffix (RomParams.shape r j)
    let p:=take (l c) w (min cap w) 0 i
    have pBound : p.2 ≤ i := take_index (l c) w (min cap w) 0 i 
    have e:capAt r j c=cap:=by simpa using (caps 0 (by simp)).symm
    rw [if_neg (by omega)] at pc
    obtain ⟨x,st,cy,step,cheap,bound,xpc,values,keep,writes,base⟩:=one sg r j ⟨c,hc⟩ w i hw hi s pc rom env (area.writable ⟨c,hc⟩)
    simp only [e] at bound values writes
    have pos:x.getReg .x11=s.getReg .x11:=keep _ (by decide)
    have addr (i:Nat):destination x j i=destination s j i:=by unfold destination;rw [pos]
    have xro:=loaded_write rom area ⟨c,hc⟩ _ writes
    have shifted:∀k<rest.length,(rest[k]?).getD 0=capAt r j (c+1+k):=by
      intro k hk
      simpa only [List.getElem?_cons_succ, Nat.add_right_comm c 1 k, Nat.add_assoc] using caps (k+1) (by simp;omega)
    obtain ⟨t,st',cy',more,ch',b',final,kept,ro,endBytes,outer,retAddr⟩:=ih (c+1) (w-p.1) p.2
      (lt_of_le_of_lt (Nat.sub_le ..) hw) (lt_of_le_of_lt pBound hi) (by omega) shifted x xpc (area_reg area pos) xro values
    refine ⟨t,_,_,step.trans more,by omega,?_,final,keep.trans kept (by decide) (by decide),ro,?_,?_,?_⟩
    · change cy+cy'≤27*(rest.length+1)+16*(takeReads (l c) w (min cap w) 0 i+rowReads l rest (c+1) (w-p.1) p.2)
      change cy'≤27*rest.length+16*rowReads l rest (c+1) (w-p.1) p.2 at b'
      change cy≤27+16*takeReads (l c) w (min cap w) 0 i at bound
      omega
    · intro k hk
      cases k with
      | zero=>
        simp only [Nat.add_zero,emitted]
        rw [outer _ (by intro k hk;rw [addr];apply dest_ne s j c (c+1+k) (by omega) (by omega) (by omega)),
          writes,if_pos rfl]
      | succ k=>
        have small:k<rest.length:=by simpa using hk
        have stored:=endBytes k small
        rw [addr,show c+1+k=c+(k+1) by omega] at stored
        exact stored
    · intro a outside
      have tail:∀k<rest.length,a≠destination x j (c+1+k):=by
        intro k hk;rw [addr,show c+1+k=c+(k+1) by omega]
        exact outside (k+1) (by simpa using hk)
      rw [outer a tail,writes,if_neg (by simpa using outside 0 (by simp))]
    · rw [retAddr]
      cases rest with
      | nil=>exact base
      | cons a as=>exact addr 0
#print axioms walk
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def jumpWords:List (BitVec 32):=[0xdf5ff06f#32]
theorem jumpCode (sg:Bool):CodeAt (image sg) (atPC sg 0x34d8) jumpWords :=by
  cases sg
  · exact Verify.Code.codeAt 2358 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 3311 _ (by decide) (by decide +kernel)
shrincs_block jumpVF := symRun {} jumpWords 0x34d8#64 2
shrincs_block jumpSG := symRun {} jumpWords 0x43bc#64 2
abbrev jumpState (sg:Bool) (s:MachineState) := (if sg then jumpSG.res else jumpVF.res).toState s

theorem jump (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x34d8) :
    let t:=jumpState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x32cc ∧ (∀r,t.getReg r=s.getReg r) ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound jumpVF (jumpCode false) s pc (by trivial)
    · exact symRun_sound jumpSG (jumpCode true) s pc (by trivial)
  · cases sg <;>rfl
  · cases sg
    · exact fun r=>SymState.regsPreserved (st:=jumpVF.res.st) (clob:=[]) (by decide) s _ r (by simp)
    · exact fun r=>SymState.regsPreserved (st:=jumpSG.res.st) (clob:=[]) (by decide) s _ r (by simp)
  · cases sg <;>exact fun _=>rfl

theorem pad (sg:Bool) (j:Fin 12) (s:MachineState) (pc:s.pc=atPC sg 0x34cc) (row:s.getReg .x12=.ofNat 64 j.val)
    (base:s.getReg .x16=destination s j 0) (area:Area sg s j) (rom:Loaded sg s) :
    ∃ (t:MachineState) (k:Nat),Steps (image sg) s k k t ∧ k≤4 ∧ t.pc=atPC sg 0x32cc ∧
      RegsPreserved [.x7] s t ∧ Loaded sg t ∧
      ∀ a,t.getByte a=if j.val≠5 ∧ a=destination s j 4 then 0#8 else s.getByte a :=by
  obtain ⟨step,uc,_,keep,ram⟩:=padTest_run sg s pc
  let u:=padTestState sg s
  have cmp:∀j:Fin 12,(BitVec.ofNat 64 j.val=5#64)↔j.val=5:=by decide +kernel
  rw [row] at uc
  by_cases same:j.val=5
  · rw [if_pos ((cmp j).mpr same)] at uc
    exact ⟨u,2,step,by decide,uc,keep,loaded_mem rom ram,fun a=>by simpa [same] using bytes_same ram a⟩
  · rw [if_neg (fun eq=>same ((cmp j).mp eq))] at uc
    have adr:RowBytes.ptr u .padding=destination s j 4:=by
      change u.getReg .x16+4#64=_
      rw [keep _ (by decide),base]
      simp only [destination,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨store,vc,regs,write⟩:=RowBytes.store u sg .padding uc (adr ▸ (area.writable 4))
    let v:=RowBytes.state u .padding
    obtain ⟨jt,tc,r2,m2⟩:=jump sg v vc
    have frame:RegsPreserved [.x7] s (jumpState sg v):=fun r hr=>(r2 r).trans ((regs r).trans (keep r hr))
    have endBytes:∀a,(jumpState sg v).getByte a=if a=destination s j 4 then 0#8 else s.getByte a:=by
      intro a
      rw [bytes_same m2,write,adr,bytes_same ram]
      rfl
    exact ⟨_,4,step.trans (store.trans jt),by decide,tc,frame,loaded_write rom area 4 _ endBytes,
      fun a=>by simpa [same] using endBytes a⟩
#print axioms pad
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev allChanges:List Reg:=[.x1,.x7,.x8,.x16,.x19,.x22,.x23,.x24,.x25,.x26,.x27,.x29,.x31]
def cost (d:Decoded) (j:Fin 12) := 18+27*columnCount j+
      16*rowReads (suffix (RomParams.shape d.route j)) (rowCaps d.route j) 0 (rowWeight j) (chosen d j)

theorem emit (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x33fc) (rom:Loaded sg s) (area:Area sg s j)
    (base:s.getReg .x9=locationAt sg (shapeOff sg d.route 0)) (weights:s.getReg .x18=locationAt sg (wtOff sg 0))
    (row:s.getReg .x12=.ofNat 64 j.val) (rank:s.getReg .x19=.ofNat 64 (chosen d j))
    (stride:s.getReg .x20=38#64) (size:s.getReg .x21=190#64) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤cost d j ∧
      t.pc=atPC sg 0x32cc ∧ RegsPreserved allChanges s t ∧ Loaded sg t ∧
      (∀k:Fin 5,t.getByte (destination s j k.val)=.ofNat 8 (d.digits j k.val)) ∧
      ∀ a,(∀k:Fin 5,a≠destination s j k.val) → t.getByte a=s.getByte a :=by
  obtain ⟨u,first,uc,env,h1,m1⟩:=setup sg d.route j (chosen d j) s pc rom base weights row rank stride size
  let caps:=rowCaps d.route j
  obtain ⟨length,wt,_,_⟩:=lexical_size d.route j
  have height:columnCount j≤5:=by unfold columnCount;split <;>decide
  have positive:0<columnCount j:=by unfold columnCount;omega
  have uaddr (k:Nat):destination u j k=destination s j k:=by unfold destination;rw[h1 _ (by decide)]
  have ok:Area sg u j:=area_reg area (h1 _ (by decide))
  have ro:=loaded_mem rom m1
  obtain ⟨v,a,b,scan,cheap,bill,vc,h2,vrom,digits,untouched,base16⟩:=walk sg d.route j caps 0 (rowWeight j) (chosen d j) wt
    (chosen_small x d hit j) (by simpa using length) (fun k _=>by simp [caps,capAt]) u
    (by simpa only [if_neg (Nat.ne_of_lt positive)] using uc) ok ro env
  have live:RegsPreserved allChanges s v:=h1.trans h2 (by decide) (by decide)
  have vaddr (k:Nat):destination v j k=destination s j k:=by unfold destination;rw[live _ (by decide)]
  have non:caps≠[]:=by intro no;change caps.length=columnCount j at length;rw[no] at length;simp at length;omega
  rw [if_neg non,uaddr] at base16
  obtain ⟨t,k,last,small,done,h3,trom,bytes⟩:=pad sg j v vc ((live _ (by decide)).trans row) (by rwa[vaddr]) (area_reg area (live _ (by decide))) vrom
  refine ⟨_,_,_,(first.trans scan).trans last,by omega,?_,done,live.trans h3 (by decide) (by decide),trom,?_,?_⟩
  · dsimp [cost];dsimp only [caps] at bill;rw[length] at bill;omega
  · intro l
    rw [bytes,vaddr]
    by_cases active:l.val<caps.length
    · have diff:¬(j.val≠5 ∧ destination s j l.val=destination s j 4):=by
        rintro ⟨short,eq⟩
        have len:caps.length=4:=by rw[length,columnCount,if_neg short]
        exact dest_ne s j l.val 4 (Nat.le_of_lt l.isLt) (by decide) (by omega) eq
      rw [if_neg diff]
      have raw:=digits l.val active
      rw [Nat.zero_add,uaddr,stored sg s rom x d hit] at raw
      exact raw
    · have lastCol : j.val≠5 ∧ l.val=4 :=by
        have jj:=l.isLt
        change caps.length=columnCount j at length
        unfold columnCount at length
        split at length <;>omega
      rw [lastCol.2,if_pos ⟨lastCol.1,rfl⟩,padded_zero sg s rom x d hit j lastCol.1]
  · intro a outside
    rw [bytes,vaddr,if_neg (fun eq=>outside 4 eq.2),untouched,bytes_same m1]
    intro k hk;rw[Nat.zero_add,uaddr]
    exact outside ⟨k,by change caps.length=columnCount j at length;omega⟩
#print axioms emit
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def leafAddr (s:MachineState) (j:Fin 12):Word:=s.getReg .x15+.ofNat 64 j.val
abbrev leafRegs:List Reg:=[.x7,.x16,.x29]
theorem leaf (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x32d8) (row:s.getReg .x12=.ofNat 64 j.val) (rom:Loaded sg s)
    (ok:accessValid (s.getReg .x10+8#64) 8=true) (limb:(s.getMem (s.getReg .x10+8#64)).toNat=word64 x 1)
    (lane:s.getReg .x5=locationAt sg (laneOff sg 0)) (write:accessValid (leafAddr s j) 1=true) :
    ∃ (t:MachineState) (k:Nat),Steps (image sg) s k k t ∧ k≤12 ∧ t.pc=atPC sg 0x3308 ∧
      t.getReg .x7=.ofNat 64 (rankLane j) ∧ RegsPreserved leafRegs s t ∧
      (∀ a,t.getByte a=if a=leafAddr s j then .ofNat 8 (d.leaves j) else s.getByte a) ∧
      ∀ a,a≠alignToDword (leafAddr s j)→t.getMem a=s.getMem a :=by
  obtain ⟨u,n,first,cheap,upc,ms,mreg,mmem⟩:=mask sg j s pc row
  have ptr:u.getReg .x10=s.getReg .x10:=mreg _ (by decide)
  obtain ⟨read,vpc,picked,laneAddr,rreg,rmem⟩:=extract_run sg u upc (by rwa[ptr])
  let v:=extractState sg u
  have two:RegsPreserved leafRegs s v:=mreg.trans rreg (by decide) (by decide)
  have mv:∀a,v.getMem a=s.getMem a:=fun a=>(rmem a).trans (mmem a)
  have p8:(v.getReg .x16).toNat=d.leaves j:=by
    rw [picked,ptr,mmem,(mreg _ (by decide)).trans row,ms]
    exact leaf_number j _ x d hit limb
  have addr:∀(b:Bool)(i:Fin 12),locationAt b (laneOff b 0)+.ofNat 64 i.val=locationAt b (laneOff b i):=by decide +kernel
  have limit:∀(b:Bool)(i:Fin 12),laneOff b i<sizeFor b:=by decide +kernel
  have lv:v.getReg .x7=locationAt sg (laneOff sg j):=by rw [laneAddr,(mreg _ (by decide)).trans lane,(mreg _ (by decide)).trans row,addr]
  obtain ⟨metaRead,apc,num,r3,m3⟩:=RowRead.read sg .lane v vpc (lv ▸ byteAccess sg _ (limit sg j))
  let a:=RowRead.next .lane v
  have value:a.getReg .x7=.ofNat 64 (rankLane j):=by
    apply SuffixSteps.natword;apply num.trans
    change (v.getByte (v.getReg .x7)).toNat=_
    rw [lv,bytes_same mv];exact (meta_reads sg j s rom).2.1
  obtain ⟨pointer,bpc,target,r4,m4⟩:=leafDst_run sg a apc
  let b:=leafDstState sg a
  have reg3:RegsPreserved leafRegs s a:=two.trans r3 (by decide) (by decide)
  have reg4:RegsPreserved leafRegs s b:=reg3.trans r4 (by decide) (by decide)
  have addrB:RowBytes.ptr b .leaf=leafAddr s j:=by
    change b.getReg .x29+0#64=_
    rw [BitVec.add_zero,target,reg3 _ (by decide),(reg3 _ (by decide)).trans row];rfl
  have byteB:RowBytes.value b .leaf=.ofNat 8 (d.leaves j):=by
    change (b.getReg .x16).truncate 8=_
    rw [r4 _ (by decide),r3 _ (by decide)];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,p8]
  obtain ⟨store,done,hold,bytes⟩:=RowBytes.store b sg .leaf bpc (addrB ▸ write)
  have mem4:∀v,b.getMem v=s.getMem v:=fun t=>(m4 t).trans ((m3 t).trans (mv t))
  refine ⟨_,_,first.trans (read.trans (metaRead.trans (pointer.trans store))),by omega,done,
    (hold _).trans ((r4 _ (by decide)).trans value),fun q h=>(hold q).trans (reg4 q h),?_,?_⟩
  · intro p;rw [bytes,addrB,byteB,bytes_same mem4]
  · intro p ne
    change (b.setByte _ _).getMem p=_
    rw [getMem_setByte_ne b _ _ p (addrB ▸ ne),mem4]
#print axioms leaf
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def rankAddress (s:MachineState) (j:Fin 12) := s.getReg .x10 + BitVec.ofNat 64 (8*rankLane j)
abbrev rankChanges : List Reg := [.x7,.x16,.x29,.x31]
theorem rank_data (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x3308) (rom:Loaded sg s) (row:s.getReg .x12=.ofNat 64 j.val)
    (lane:s.getReg .x7=.ofNat 64 (rankLane j)) (ok:accessValid (rankAddress s j) 8=true)
    (limb:(s.getMem (rankAddress s j)).toNat=word64 x (rankLane j))
    (low:s.getReg .x17=locationAt sg (RomParams.lowOff sg 0)) (shift:s.getReg .x6=locationAt sg (shiftOff sg 0))
    (ones:s.getReg .x14=0xffffffffffffffff#64) (high:(s.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat))) :
    ∃ t,Steps (image sg) s 14 14 t ∧ t.pc=atPC sg 0x3340 ∧ t.getReg .x7=6#64 ∧
      t.getReg .x29 ||| ((t.getReg .x31) <<< ((t.getReg .x16).toNat%64)) = .ofNat 64 (d.ranks j) ∧
      RegsPreserved rankChanges s t ∧ ∀a,t.getMem a=s.getMem a :=by
  have ran:∀i:Fin 12,BitVec.ofNat 64 (rankLane i) <<< 3=BitVec.ofNat 64 (8*rankLane i):=by decide +kernel
  have ptr:s.getReg .x10+(s.getReg .x7 <<< 3)=rankAddress s j:=by rw[lane,ran];rfl
  obtain ⟨step,uc,lptr,sptr,word,f,mem⟩:=rankLaneWord_run sg s pc (ptr ▸ ok)
  let u:=rankLaneWordState sg s
  have dirs:∀ (b:Bool)(i:Fin 12),locationAt b (RomParams.lowOff b 0)+.ofNat 64 i.val=locationAt b (RomParams.lowOff b i) ∧
    locationAt b (shiftOff b 0)+.ofNat 64 i.val=locationAt b (shiftOff b i) ∧
    RomParams.lowOff b i<sizeFor b ∧ shiftOff b i<sizeFor b:=by decide +kernel
  obtain ⟨al,as',bl,bs⟩:=dirs sg j
  have ls:u.getReg .x16=locationAt sg (RomParams.lowOff sg j):=by rw[lptr,low,row,al]
  have ss:u.getReg .x29=locationAt sg (shiftOff sg j):=by rw[sptr,shift,row,as']
  have wc:(u.getReg .x7).toNat=word64 x (rankLane j):=by rw[word,ptr];exact limb
  obtain ⟨load,vc,num,get,ram⟩:=RowRead.read sg .shift u uc (ss ▸ byteAccess sg _ bs)
  let v:=RowRead.next .shift u
  have l16:v.getReg .x16=locationAt sg (RomParams.lowOff sg j):=(get _ (by decide)).trans ls
  obtain ⟨load2,wc',number,regs,ram'⟩:=RowRead.read sg .bits v vc (l16 ▸ byteAccess sg _ bl)
  let w:=RowRead.next .bits v
  have r1:RegsPreserved rankChanges s v:=f.trans get (by decide) (by decide)
  have r2:RegsPreserved rankChanges s w:=r1.trans regs (by decide) (by decide)
  have vm:∀a,v.getMem a=s.getMem a:=fun a=>(ram a).trans (mem a)
  have wm:∀a,w.getMem a=s.getMem a:=fun a=>(ram' a).trans (vm a)
  have n:(w.getReg .x16).toNat=rankBits j:=by
    apply number.trans
    change (v.getByte (v.getReg .x16)).toNat=_
    rw[l16,bytes_same vm]
    exact (meta_reads sg j s rom).1
  have sr:(v.getReg .x29).toNat=rankOffset j:=by
    apply num.trans
    change (u.getByte (u.getReg .x29)).toNat=_
    rw[ss,bytes_same mem]
    exact (meta_reads sg j s rom).2.2
  obtain ⟨rank,done,six,bits,l,h,num',r3,m3⟩:=fields sg j w wc' x d hit (SuffixSteps.natword _ _ n)
    ((regs _ (by decide)).trans (SuffixSteps.natword _ _ sr)) ((r2 _ (by decide)).trans ones) ((r2 _ (by decide)).trans row)
    (by rw [regs _ (by decide : Reg.x7∉[RowRead.dst .bits]),get _ (by decide : Reg.x7∉[RowRead.dst .shift])];exact wc)
    (by rw [r2 .x13 (by decide)];exact high)
  exact ⟨_,step.trans (load.trans (load2.trans rank)),done,six,packed_rank _ j _ bits l h num',r2.trans r3 (by decide) (by decide),
    fun a=>(m3 a).trans (wm a)⟩
#print axioms rank_data
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe Suffix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem selected_row (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x3340) (inputs:CdfHeader.Inputs sg d.route j (CdfRom.rankOfDecoded x d hit j) s)
    (area:Area sg s j) (base:s.getReg .x9=locationAt sg (shapeOff sg d.route 0))
    (weights:s.getReg .x18=locationAt sg (wtOff sg 0)) (stride:s.getReg .x20=38#64) (size:s.getReg .x21=190#64) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤138+cost d j ∧
      t.pc=atPC sg 0x32cc ∧ RegsPreserved allChanges s t ∧ Loaded sg t ∧
      (∀k:Fin 5,t.getByte (destination s j k.val)=.ofNat 8 (d.digits j k.val)) ∧
      ∀ a,(∀k:Fin 5,a≠destination s j k.val) → t.getByte a=s.getByte a :=by
  obtain ⟨u,n,c,start,cheap,lim,uc,idx,f,mem⟩:=CdfHeader.select pc inputs
  have addr (k:Nat):destination u j k=destination s j k:=by unfold destination;rw[f _ (by decide)]
  obtain ⟨t,p,b,rest,ord,bound,done,tail,ro,out,away⟩:=emit sg x d hit j u uc (loaded_mem inputs.rom mem)
    (area_reg area (f _ (by decide))) ((f _ (by decide)).trans base) ((f _ (by decide)).trans weights)
    ((f _ (by decide)).trans inputs.row) idx ((f _ (by decide)).trans stride) ((f _ (by decide)).trans size)
  exact ⟨_,_,_,start.trans rest,by omega,by omega,done,f.trans tail (by decide) (by decide),ro,
    fun k=>by simpa only [addr] using out k,
    fun a outside=>(away a (fun k=>by simpa only[addr] using outside k)).trans (bytes_same mem a)⟩
#print axioms selected_row
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Columns
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

structure Inputs (sg:Bool) (x:BitVec 256) (d:Decoded) (j:Fin 12) (s:MachineState) : Prop where
  row : s.getReg .x12=.ofNat 64 j.val
  rom : Loaded sg s
  second : accessValid (s.getReg .x10+8#64) 8=true
  word1 : (s.getMem (s.getReg .x10+8#64)).toNat=word64 x 1
  rankLanePtr : s.getReg .x5=locationAt sg (laneOff sg 0)
  writable : accessValid (leafAddr s j) 1=true
  noRom : ∀k<sizeFor sg,locationAt sg k≠leafAddr s j
  rank : accessValid (rankAddress s j) 8=true
  rankWord : (s.getMem (rankAddress s j)).toNat=word64 x (rankLane j)
  separateRank : rankAddress s j≠alignToDword (leafAddr s j)
  low : s.getReg .x17=locationAt sg (RomParams.lowOff sg 0)
  shift : s.getReg .x6=locationAt sg (shiftOff sg 0)
  ones : s.getReg .x14=0xffffffffffffffff#64
  high : (s.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat))
  rows : s.getReg .x28=locationAt sg (CdfRom.rowOff sg d.route 0)
  groups : s.getReg .x30=locationAt sg (offsetOf sg 0xffd82c 0xffd832)
  stack : accessValid (s.getReg .x2) 8=true
  lowTable : s.getMem (s.getReg .x2)=locationAt sg (offsetOf sg 0xffdf0c 0xffdf12)
  splitStack : s.getReg .x2≠alignToDword (leafAddr s j)
  area : Area sg s j
  base : s.getReg .x9=locationAt sg (shapeOff sg d.route 0)
  weights : s.getReg .x18=locationAt sg (wtOff sg 0)
  stride : s.getReg .x20=38#64
  size : s.getReg .x21=190#64
  splitFields : ∀k:Fin 5,leafAddr s j≠destination s j k

theorem row (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x32d8) (env:Inputs sg x d j s) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤164+Columns.cost d j ∧
      t.pc=atPC sg 0x32cc ∧ RegsPreserved allChanges s t ∧ Loaded sg t ∧
      t.getByte (leafAddr s j)=.ofNat 8 (d.leaves j) ∧ (∀k:Fin 5,t.getByte (destination s j k)=.ofNat 8 (d.digits j k)) ∧
      ∀ a,a≠leafAddr s j → (∀k:Fin 5,a≠destination s j k) → t.getByte a=s.getByte a :=by
  obtain ⟨u,n,left,fee,uc,lane,r1,leafBytes,awayWord⟩:=leaf sg x d hit j s pc env.row env.rom env.second env.word1 env.rankLanePtr env.writable
  have ro:Loaded sg u:=by
    intro k hk;change u.getByte (locationAt sg k)=_
    rw [leafBytes,if_neg (env.noRom k hk)];exact env.rom k hk
  have indir:rankAddress u j=rankAddress s j:=by unfold rankAddress;rw[r1 _ (by decide)]
  obtain ⟨v,middle,vc,six,key,r2,m2⟩:=rank_data sg x d hit j u uc ro ((r1 _ (by decide)).trans env.row) lane
    (indir ▸ env.rank) (by rw[indir,awayWord _ env.separateRank];exact env.rankWord)
    ((r1 _ (by decide)).trans env.low) ((r1 _ (by decide)).trans env.shift) ((r1 _ (by decide)).trans env.ones)
    (by rw[r1 _ (by decide)];exact env.high)
  have both:RegsPreserved rankChanges s v:=r1.trans r2 (by decide) (by decide)
  have sp:v.getReg .x2=s.getReg .x2:=both _ (by decide)
  let new:CdfHeader.Inputs sg d.route j (CdfRom.rankOfDecoded x d hit j) v:=
    ⟨(both _ (by decide)).trans env.row,six,(both _ (by decide)).trans env.rows,(both _ (by decide)).trans env.groups,
    (both _ (by decide)).trans env.ones,sp ▸ env.stack,by rw[sp,m2,awayWord _ env.splitStack];exact env.lowTable,key,loaded_mem ro m2⟩
  have addr (k:Nat):destination v j k=destination s j k:=by unfold destination;rw[both _ (by decide)]
  obtain ⟨t,a,b,rest,cheap,lim,done,last,final,out,far⟩:=selected_row sg x d hit j v vc new (area_reg env.area (both _ (by decide)))
    ((both _ (by decide)).trans env.base) ((both _ (by decide)).trans env.weights) ((both _ (by decide)).trans env.stride) ((both _ (by decide)).trans env.size)
  refine ⟨_,_,_,(left.trans middle).trans rest,by omega,by omega,done,both.trans last (by decide) (by decide),final,?_,?_,?_⟩
  · rw[far _ (fun k=>by rw[addr];exact env.splitFields k),bytes_same m2,leafBytes,if_pos rfl]
  · intro k;simpa only [addr] using out k
  · intro a ne outside;rw [far _ (fun k=>by rw[addr];exact outside k),bytes_same m2,leafBytes,if_neg ne]
#print axioms row
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end
