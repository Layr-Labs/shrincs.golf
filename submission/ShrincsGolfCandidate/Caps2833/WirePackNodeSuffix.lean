import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WirePackLayout
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePackAccLimits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def tailBase (r : Bool) (i : Fin 172) : Word :=
  .ofNat 64 (if i.val < 138+routeN r then 0x1904b0 else 0x11c00-24*(2+routeN r))

private theorem tail_math : ∀ (r : Bool) (i : Fin 172), (136 : Nat) ≤ i.val →
   let n:=BitVec.ofNat 64 i.val
   let x:=tailBase r i+(n+0xffffffffffffff78#64)*24
   let k:=(BinOp.w .sub).eval 0 (BinOp.sltu.eval n (.ofNat 64 (138+routeN r))) &&& 13
   x=.ofNat 64 (slot r i.val) ∧ x+8=.ofNat 64 (slot r i.val+8) ∧
   x+16=.ofNat 64 (slot r i.val+16) ∧ k=.ofNat 64 (shift r i.val) := by decide +kernel

theorem suffix (s : MachineState) (r : Bool) (i : Fin 172) (start : (136 : Nat) ≤ i.val)
    (pc : s.pc=0x26f8#64) (idx : s.getReg .x10=.ofNat 64 i.val) (stride : s.getReg .x12=24#64)
    (base : s.getReg .x21=tailBase r i)
    (count : s.getMem (s.getReg .x2+16#64)=.ofNat 64 (138+routeN r))
    (valid : accessValid (s.getReg .x2+16#64) 8=true) :
    let t:=b26f8 s
    Steps signImage s 9 12 t ∧ Addresses r i t ∧ RegsPreserved addrRegs s t ∧ ∀q,t.getMem q=s.getMem q := by
  have E:=b26f8_steps s pc (by exact valid)
  have ⟨lo,hi,extra,bits⟩:=tail_math r i start
  let addr:=s.getReg .x21+(s.getReg .x10+0xffffffffffffff78#64)*s.getReg .x12
  have A : addr=tailBase r i+(.ofNat 64 i.val+0xffffffffffffff78#64)*24 := by
    dsimp [addr];rw [base,idx,stride]
  refine ⟨E,?_,?_,fun _=>rfl⟩
  · constructor
    · rfl
    · change addr=_;exact A.trans lo
    · change addr+8#64=_;rw [A];exact hi
    · change addr+16#64=_;rw [A];exact extra
    · change (BinOp.w .sub).eval 0 (BinOp.sltu.eval (s.getReg .x10) (s.getMem (s.getReg .x2+16#64))) &&& 13=_
      rw [idx,count];exact bits
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms suffix
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem pick_math : ∀ (r : Bool) (i : Fin 172), (136 : Nat) ≤ i.val →
   ((((BinOp.w .add).eval (.ofNat 64 i.val) 0xffffffffffffff78#64).ult (.ofNat 64 (2+routeN r))=true) ↔
       i.val < 138+routeN r) := by decide +kernel

theorem dispatch (s : MachineState) (r : Bool) (sp : Word) (i : Fin 172)
    (pc : s.pc=0x26a4#64) (idx : s.getReg .x10=.ofNat 64 i.val) (fixed : NodeConst r sp s)
    (v16 : accessValid (sp+16#64) 8=true) (v24 : accessValid (sp+24#64) 8=true) :
    ∃ t n c, Steps signImage s n c t ∧ c≤18 ∧ Addresses r i t ∧ RegsPreserved addrRegs s t ∧ ∀q,t.getMem q=s.getMem q := by
  by_cases first : i.val<50
  · have ⟨step,a,reg,mem⟩:=node_first r sp s fixed pc i idx first
    exact ⟨_,_,_,step,by decide,a,reg,mem⟩
  by_cases second : i.val<136
  · have ⟨step,a,reg,mem⟩:=node_mid r sp s fixed pc i idx (by omega) second
    exact ⟨_,_,_,step,by decide,a,reg,mem⟩
  let a:=b26a4 s
  let b:=b26c0 a
  let d:=b26e8 b
  have P:=branch1 s
  rw [fixed.first,idx] at P
  change a.pc=(if (BitVec.ofNat 64 i.val).ult (50#64) then 0x26a8#64 else 0x26c0#64) at P
  rw [if_neg (fun h=>first ((fixed_lt i 50 (by decide)).mp h))] at P
  have Q:=branch2 a
  change b.pc=(if (s.getReg .x10).ult (s.getReg .x19) then _ else _) at Q
  rw [fixed.border,idx] at Q
  change b.pc=(if (BitVec.ofNat 64 i.val).ult (136#64) then 0x26c4#64 else 0x26e8#64) at Q
  rw [if_neg (fun h=>second ((fixed_lt i 136 (by decide)).mp h))] at Q
  have pre:=((b26a4_steps s pc (by trivial)).trans (b26c0_steps a P (by trivial))).trans
    (b26e8_steps b Q (by change accessValid (s.getReg .x2+24#64) 8=true; rw [fixed.stack];exact v24))
  have dest : d.pc=(if (!(((BinOp.w .add).eval (s.getReg .x10) 0xffffffffffffff78#64).ult (s.getReg .x11)))
      then 0x26f8#64 else 0x26f4#64) := rfl
  rw [idx,fixed.span] at dest
  have test:=pick_math r i (by omega)
  have last : ∀ (t : MachineState) (k : Nat), Steps signImage s k k t → t.pc=0x26f8#64 → t.getReg .x21=tailBase r i →
        RegsPreserved addrRegs s t → (∀q,t.getMem q=s.getMem q) → k≤6 →
        ∃ u n c, Steps signImage s n c u ∧ c≤18 ∧ Addresses r i u ∧ RegsPreserved addrRegs s u ∧ ∀q,u.getMem q=s.getMem q := by
    intro t k run p base regs mem cheap
    have stack: t.getReg .x2=sp := (regs _ (by decide)).trans fixed.stack
    obtain ⟨endrun,ad,kept,rest⟩:=suffix t r i (by omega) p ((regs _ (by decide)).trans idx)
      ((regs _ (by decide)).trans fixed.stride) base (by rw [stack,mem];exact fixed.pathEnd) (by rwa [stack])
    exact ⟨_,_,_,run.trans endrun,by omega,ad,fun q h=>(kept q h).trans (regs q h),fun q=>(rest q).trans (mem q)⟩
  by_cases early : i.val<138+routeN r
  · rw [test.mpr early] at dest
    let u:=b26f4 d
    apply last u 6 (pre.trans (b26f4_steps d dest (by trivial))) rfl _ _ (fun _=>rfl) (by decide)
    · change (BinOp.w .add).eval (s.getReg .x16) 1200#64=_
      rw [fixed.addr0,tailBase,if_pos early];rfl
    · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
  · have no : (((BinOp.w .add).eval (.ofNat 64 i.val) 0xffffffffffffff78#64).ult (.ofNat 64 (2+routeN r)))=false := by
      exact Bool.eq_false_iff.mpr (fun z=>early (test.mp z))
    rw [no] at dest
    apply last d 5 pre dest _ _ (fun _=>rfl) (by decide)
    · change s.getMem (s.getReg .x2+24#64)=_
      rw [fixed.stack,tailBase,if_neg early];exact fixed.pathBase
    · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def supplies (x : Word) (raw : Raw) (pos n : Nat) :=
  ∀ j<n, x.getLsbD j=raw.getLsbD (pos+j)
def lowMask (n : Nat) := BitVec.ofNat 8 (2^n-1)
def byteMask (pos n : Nat) := lowMask n <<< (pos%8)
def part (x : Word) (pos n : Nat) := ((x.truncate 8) &&& lowMask n) <<< (pos%8)
def index (pos : Nat) (bound : pos<22664) : ByteIndex := ⟨pos/8,by omega⟩

private theorem lowMask_bit (n k : Nat) (hn : n≤8) (hk : k<8) :
    (lowMask n).getLsbD k=decide (k<n) := by
  interval_cases n <;> interval_cases k <;> decide

theorem part_matches (raw : Raw) (x : Word) (pos len n : Nat) (bits : supplies x raw pos len)
    (bound : pos<22664) (available : n≤len) (fits : n+pos%8≤8) :
    part x pos n = targetByte raw (index pos bound) &&& byteMask pos n := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  change i<8 at hi
  have max : n≤8 := by omega
  by_cases left : pos%8 ≤ i
  · have H : i-pos%8<8 := by omega
    have no : ¬ i<pos%8 := by omega
    have M : (lowMask n)[i-pos%8]=decide (i-pos%8 < n) := by simpa [H] using lowMask_bit n (i-pos%8) max H
    by_cases inside : i-pos%8 < n
    · have eq := bits (i-pos%8) (by omega)
      have A : 8*(pos/8)+i=pos+(i-pos%8) := by omega
      simp [part,byteMask,targetByte,index,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',hi,H,
        no,left,M,inside,eq,A]
    · simp [part,byteMask,BitVec.getLsbD_shiftLeft,hi,H,no,left,M,inside]
  · have less : i<pos%8 := by omega
    simp [part,byteMask,BitVec.getLsbD_shiftLeft,hi,less,left]

theorem shift_supply {x : Word} {raw : Raw} {pos len n : Nat}
    (src : supplies x raw pos len) (room : len≤64) (fits : n≤len) :
    supplies (x >>> n) raw (pos+n) (len-n) := by
  intro j hj
  have max : j<64 := by omega
  have H := src (n+j) (by omega)
  simpa [BitVec.getLsbD_ushiftRight,max,Nat.add_assoc,Nat.add_comm j n] using H

#print axioms part_matches
#print axioms shift_supply
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev BitIndex := Fin 22664

def has (m : Mask) (k : BitIndex) := (m (index k k.isLt)).getLsbD (k.val%8)=true
def includesMask (old new : Mask) := ∀ k,has old k → has new k
def covers (m : Mask) (pos n : Nat) := ∀ k : BitIndex,pos≤k.val → k.val<pos+n → has m k

theorem mark_extends (m : Mask) (j : ByteIndex) (bits : BitVec 8) :
    includesMask m (markByte m j bits) := by
  intro k hold
  unfold has at *
  by_cases same : index k k.isLt=j
  · simp only [markByte,if_pos same,BitVec.getLsbD_or,hold,Bool.true_or]
  · simpa only [markByte,if_neg same] using hold

theorem mark_covers (m : Mask) (pos n : Nat) (bound : pos<22664) (fits : n+pos%8≤8) :
    covers (markByte m (index pos bound) (byteMask pos n)) pos n := by
  intro k lo hi
  have K := k.isLt
  have j : index k k.isLt=index pos bound := Fin.ext (by change k.val/8=pos/8;omega)
  have off : pos%8≤k.val%8 := by omega
  have small : k.val%8-pos%8<n := by omega
  have length : n≤8 := by omega
  have mr : k.val%8<8 := Nat.mod_lt _ (by decide)
  have lower : k.val%8-pos%8<8 := by omega
  have no : ¬ k.val%8<pos%8 := by omega
  have bits : (lowMask n).getLsbD (k.val%8-pos%8)=true := by
    interval_cases n <;> unfold lowMask <;> generalize x : k.val%8-pos%8=a at * <;> interval_cases a <;> decide
  unfold has;rw [markByte,if_pos j,BitVec.getLsbD_or]
  have ok : (byteMask pos n).getLsbD (k.val%8)=true := by
    simp only [byteMask,BitVec.getLsbD_shiftLeft,mr,decide_true,off,no,decide_false,Bool.not_false,Bool.true_and,bits]
  rw [ok,Bool.or_true]

theorem covers_more {a b : Mask} {pos n : Nat} (cov : covers a pos n) (more : includesMask a b) :
    covers b pos n := fun k lo hi=>more k (cov k lo hi)
theorem covers_join {m : Mask} {pos n k : Nat} (a : covers m pos n) (b : covers m (pos+n) k) :
    covers m pos (n+k) := by
  intro i lo hi
  by_cases low : i.val < pos+n
  · exact a i lo low
  · exact b i (by omega) (by omega)

theorem complete {s : MachineState} {raw : Raw} {m : Mask} (output : emitted s raw m)
    (all : covers m 0 22664) : wireAt s raw := by
  apply emitted_full output
  intro j
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have J:=j.isLt
  have small : i<8 := hi
  let k : BitIndex := ⟨8*j.val+i,by omega⟩
  have done:=all k (Nat.zero_le _) k.isLt
  have same : index k k.isLt=j := Fin.ext (by change (8*j.val+i)/8=j.val;omega)
  have rem : k.val%8=i := by dsimp [k];omega
  unfold has at done
  rw [same,rem] at done
  rw [done]
  have ones : ∀j : Fin 8, (255#8).getLsbD j.val=true := by decide
  exact (ones ⟨i,hi⟩).symm
#print axioms mark_covers
#print axioms complete
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option exponentiation.threshold 24000

theorem supplies_of_slice {x : Word} {raw : Raw} {pos n : Nat}
    (eq : raw.toNat/2^pos%2^n=x.toNat%2^n) : supplies x raw pos n := by
  have E : raw.extractLsb' pos n=x.truncate n := by
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth] using eq
  intro j hj
  have T:=congrArg (fun v : BitVec n=>v.getLsbD j) E
  simpa only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,hj,decide_true,Bool.true_and] using T.symm

private theorem left64 (v : Nat) :
    (v%2^112)%2^64=(BitVec.ofNat 64 v).toNat%2^64 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 64≤112)),BitVec.toNat_ofNat,Nat.mod_mod]
private theorem high48 (v top : Nat) :
    (v%2^112)/2^64%2^48 = (BitVec.ofNat 64 (v/2^64%2^48+top*2^48)).toNat%2^48 := by
  change (v%(2^64*2^48))/2^64%2^48=_
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 48≤64))]
  rw [Nat.add_mul_mod_self_right,Nat.mod_mod]

theorem node_words (s : MachineState) (r : Bool) (m : Material) (i : Fin 172)
    (valid : Valid r m) (out : outputAt s r m) :
    supplies (s.getMem (.ofNat 64 (slot r i.val))) (encode r m) (112*i.val) 64 ∧
    supplies (s.getMem (.ofNat 64 (slot r i.val+8))) (encode r m) (112*i.val+64) 48 := by
  let raw:=encode r m
  have main:=node_slice valid i
  have L:=subslice raw.toNat (112*i.val) 112 0 64 (by decide)
  have H:=subslice raw.toNat (112*i.val) 112 64 48 (by decide)
  obtain ⟨x,y,_⟩:=out.1 i
  change s.getMem (.ofNat 64 (slot r i.val))=.ofNat 64 (m.nodes i) at x
  change s.getMem (.ofNat 64 (slot r i.val+8))=.ofNat 64 ((m.nodes i)/2^64%2^48+(_)*2^48) at y
  rw [show raw.toNat/2^(112*i.val)%2^112=m.nodes i%2^112 from main] at L H
  simp only [Nat.pow_zero,Nat.div_one,Nat.add_zero] at L
  constructor
  · apply supplies_of_slice;rw [x];exact L.symm.trans (left64 _)
  · apply supplies_of_slice;rw [y];exact H.symm.trans (high48 _ _)

theorem salt_words (s : MachineState) (r : Bool) (m : Material)
    (valid : Valid r m) (out : saltAt s m.salt) :
    supplies (s.getMem 0x10a0#64) (encode r m) 19648 64 ∧
    supplies (s.getMem 0x10a8#64) (encode r m) 19712 48 := by
  let raw:=encode r m
  have main:=encode_slice valid (2 : Fin 10)
  change raw.toNat/2^19648%2^112=m.salt%2^112 at main
  have L:=subslice raw.toNat 19648 112 0 64 (by decide)
  have H:=subslice raw.toNat 19648 112 64 48 (by decide)
  rw [main] at L H
  have first : s.getMem 0x10a0#64=.ofNat 64 m.salt := by simpa [atWord] using out 0
  have second : s.getMem 0x10a8#64=.ofNat 64 (m.salt/2^64) := by simpa [atWord] using out 1
  simp only [Nat.pow_zero,Nat.div_one,Nat.add_zero] at L
  constructor
  · apply supplies_of_slice;rw [first];exact L.symm.trans (left64 _)
  · apply supplies_of_slice;rw [second]
    refine H.symm.trans ?_
    change (m.salt%(2^64*2^48))/2^64%2^48=_
    rw [Nat.mod_mul_right_div_self,Nat.mod_mod,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 48≤64))]
#print axioms node_words
#print axioms salt_words
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem upper_half (s : MachineState) (a : Nat) (aligned : a%8=0) (room : a+6<2^64) :
    (s.getHalfword (.ofNat 64 (a+6))).toNat=(s.getMem (.ofNat 64 a)).toNat/2^48%2^16 := by
  let addr:=BitVec.ofNat 64 (a+6)
  have An : addr.toNat=a+6 := Nat.mod_eq_of_lt room
  have Al : alignToDword addr=.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,An,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a<2^64)]
    omega
  have At : byteOffset addr=6 := by rw [byteOffset_eq,An];omega
  change (s.getHalfword addr).toNat=_
  unfold MachineState.getHalfword
  rw [Al,At]
  simp only [extractHalfword,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem coarse_node (r : Bool) (m : Material) (valid : Valid r m) (i : Fin 172) (s : MachineState)
    (out : outputAt s r m) :
    let a:=slot r i.val
    let k:=shift r i.val
    let j:=m.nodes i/nodeBase
    ((s.getMem (.ofNat 64 (a+16))) <<< k) ||| (s.getHalfword (.ofNat 64 (a+14))).zeroExtend 64 = .ofNat 64 j := by
  let a:=slot r i.val
  let k:=shift r i.val
  let v:=m.nodes i
  let j:=v/nodeBase
  let lower:=v/2^64%2^48
  let p:=2^k
  obtain ⟨_,Y,Q⟩:=out.1 i
  change s.getMem (.ofNat 64 (a+8))=.ofNat 64 (lower+(j%p)*2^48) at Y
  change s.getMem (.ofNat 64 (a+16))=.ofNat 64 (j/p) at Q
  have al:=slot_aligned r i
  have room:=slot_hi r i
  change a%8=0 at al
  change a+24<2^64 at room
  have U:=upper_half s (a+8) (by omega) (by omega)
  change (s.getHalfword (.ofNat 64 (a+14))).toNat=_ at U
  rw [Y,BitVec.toNat_ofNat] at U
  have ⟨yroom,_⟩:=native_room r m valid i
  change lower+(j%p)*2^48<2^64 at yroom
  have lroom : lower<2^48:=Nat.mod_lt _ (by decide)
  have kp : k≤14 := by obtain h|h|h|h:=shift_values r i.val <;> change _= _ at h <;> dsimp [k] <;> omega
  have pp : p≤2^14:=Nat.pow_le_pow_right (by decide) kp
  have jp : j%p<2^16 := (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le (pp.trans (by decide))
  rw [Nat.mod_eq_of_lt yroom,Nat.add_mul_div_right _ _ (by decide : 0<2^48),Nat.div_eq_of_lt lroom,Nat.zero_add,Nat.mod_eq_of_lt jp] at U
  have half : (s.getHalfword (.ofNat 64 (a+14))).zeroExtend 64=BitVec.ofNat 64 (j%p) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,U]
  have J : j<2^64 := by
    have H:= valid.1 i
    change v<radix*(nodeFactor i.val*nodeBase) at H
    dsimp [j]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<nodeBase)).2
    unfold nodeFactor at H;split at H <;> dsimp [nodeBase,radix] at * <;> omega
  change ((s.getMem (.ofNat 64 (a+16))) <<< k) ||| (s.getHalfword (.ofNat 64 (a+14))).zeroExtend 64 = .ofNat 64 j
  rw [Q,half,BitVec.or_comm,bv_or_shift_eq_add (Nat.mod_lt _ (Nat.two_pow_pos k)) (by omega) ((Nat.div_mul_le_self j p).trans_lt J)]
  rw [Nat.mul_comm,Nat.mod_add_div]
#print axioms upper_half
#print axioms coarse_node
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def highSlot (sp k : Nat) : Word := .ofNat 64 (sp+148+4*k)
abbrev storing (s : MachineState) := b26a0 (b269c (b2688 s))

private theorem norm (i : Fin 172) (v : Nat) (room : v<2^32) :
    ((BinOp.w .srl).eval (.ofNat 64 v) (BinOp.sltu.eval (.ofNat 64 i.val) 136#64)).truncate 32=
      .ofNat 32 (v/(nodeFactor i.val)) := by
  have I:=i.isLt
  have small : v<2^64:=by omega
  have flag : ((BitVec.ofNat 64 i.val).ult (136#64)=true) ↔ i.val<136 := by
    change decide ((BitVec.ofNat 64 i.val).toNat < (136#64).toNat)=true ↔ _
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat];change (i.val%2^64<136) ↔ _;omega
  have low (x : BitVec 32) : (x.signExtend 64).truncate 32=x := by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,hj,show j<64 by omega]
  have cut : (BitVec.ofNat 64 v).truncate 32=BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq;simp [small,room]
  by_cases first : i.val<136
  · simp only [nodeFactor,if_pos first,BinOp.eval,flag.mpr first,if_true,low,cut]
    apply BitVec.eq_of_toNat_eq
    simp [wordResult,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,room,Nat.mod_eq_of_lt (by omega : v/2<2^32)] <;> omega
  · simp only [nodeFactor,if_neg first,BinOp.eval,if_neg (fun h=>first (flag.mp h)),low,cut,Nat.div_one]
    rfl

theorem node_digits (r : Bool) (m : Material) (valid : Valid r m) (i : Fin 172) :
    let v:=m.nodes i/nodeBase
    ((BinOp.w .srl).eval (.ofNat 64 v) (BinOp.sltu.eval (.ofNat 64 i.val) 136#64)).truncate 32=
      .ofNat 32 (F5Caps2833.Wire.hi m (i.val+1)) := by
  let v:=m.nodes i/nodeBase
  have H:=valid.1 i
  have bound : v<2^32 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<nodeBase)).2
    unfold nodeFactor at H; split at H <;> dsimp [radix,nodeBase] at * <;> omega
  dsimp only
  rw [norm i v bound]
  unfold F5Caps2833.Wire.hi atN
  simp only [dif_pos i.isLt]
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm nodeBase]

theorem store_next (s : MachineState) (pc : s.pc=0x2688#64) (r : Bool) (m : Material) (valid : Valid r m)
    (sp : Nat) (range : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (i : Fin 172)
    (idx : s.getReg .x10=.ofNat 64 i.val) (count : s.getReg .x18=172#64)
    (ptr : s.getReg .x31=.ofNat 64 (sp+148)) (high : s.getReg .x21=.ofNat 64 (m.nodes i/nodeBase)) :
    let t:=storing s
    let j:=i.val+1
    let dst:=highSlot sp j
    let value:=BitVec.ofNat 32 (F5Caps2833.Wire.hi m j)
    Steps signImage s 7 7 t ∧ t.pc=(if j=172 then 0x2800#64 else 0x26a4#64) ∧ t.getReg .x10=.ofNat 64 j ∧
      (∀q,t.getMem q=(s.setWord32 dst value).getMem q) ∧ RegsPreserved [.x10,.x13,.x14] s t := by
  let a:=b2688 s
  let b:=b269c a
  have I:=i.isLt
  have dest : a.getReg .x14=highSlot sp (i.val+1) := by
    change s.getReg .x31+((s.getReg .x10+1#64) <<< 2)=_
    rw [ptr,idx]
    apply BitVec.eq_of_toNat_eq
    simp only [highSlot,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  have A:=(b2688_steps s pc (by trivial))
  have B:=b269c_steps a rfl (by change accessValid (a.getReg .x14+0#64) 4=true;rw [BitVec.add_zero,dest]
                                simp [highSlot,accessValid,rangeValid,MEMORY_BYTES];omega)
  have C:=b26a0_steps b (by rfl) (by trivial)
  have next : (storing s).getReg .x10=.ofNat 64 (i.val+1) := by
    change s.getReg .x10+1#64=_;rw [idx];exact (BitVec.ofNat_add ..).symm
  have word : (a.getReg .x13).truncate 32=.ofNat 32 (F5Caps2833.Wire.hi m (i.val+1)) := by
    change ((BinOp.w .srl).eval (s.getReg .x21) (BinOp.sltu.eval (s.getReg .x10) 136#64)).truncate 32=_
    rw [idx,high];exact node_digits r m valid i
  refine ⟨(A.trans B).trans C,?_,next,?_,?_⟩
  · change (if ((storing s).getReg .x10 == s.getReg .x18) then 0x2800#64 else 0x26a4#64)=_
    rw [next,count]
    have same : (BitVec.ofNat 64 (i.val+1) = 172#64) ↔ i.val+1=172 := by
      constructor
      · intro e;have q:=congrArg BitVec.toNat e;change (i.val+1)%2^64=172 at q;omega
      · rintro e;rw [e]
    simp [same]
  · intro q
    change (s.setWord32 (a.getReg .x14+0#64) ((a.getReg .x13).truncate 32)).getMem q=_
    rw [BitVec.add_zero,dest,word]
  · intro reg h;cases reg <;> first | rfl | exact False.elim (h (by decide))
#print axioms node_digits
#print axioms store_next
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem salt_high (s : MachineState) (r : Bool) (m : Material) (valid : Valid r m) (salt : saltAt s m.salt) :
    let a:=(s.getHalfword 0x10ae#64).zeroExtend 64
    let d:=s.getMem 0x10b0#64 <<< 16 ||| a
    d=.ofNat 64 (m.salt/nodeBase) ∧ (d.truncate 32 >>> 1)=.ofNat 32 (F5Caps2833.Wire.hi m 0) ∧
      supplies a (encode r m) 19896 1 := by
  let z:=m.salt/nodeBase
  have B:=valid.2.2.1
  have Z : z<2^17 := by change m.salt/2^112<2^17;change m.salt<36079*(2*2^112) at B;omega
  have y:=salt 1
  have q:=salt 2
  change s.getMem 0x10a8#64=.ofNat 64 (m.salt/2^64) at y
  change s.getMem 0x10b0#64=.ofNat 64 (m.salt/2^128) at q
  have half:=upper_half s 0x10a8 (by decide) (by decide)
  change (s.getHalfword 0x10ae#64).toNat=(s.getMem 0x10a8#64).toNat/2^48%2^16 at half
  rw [y,BitVec.toNat_ofNat] at half
  have H : (s.getHalfword 0x10ae#64).toNat=z%2^16 := by dsimp [z,nodeBase];omega
  have L : (s.getHalfword 0x10ae#64).zeroExtend 64=.ofNat 64 (z%2^16) := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,H]
  have Q : s.getMem 0x10b0#64=.ofNat 64 (z/2^16) := by change s.getMem 0x10b0#64=BitVec.ofNat 64 ((m.salt/2^112)/2^16);rwa [Nat.div_div_eq_div_mul]
  have D : s.getMem 0x10b0#64 <<< 16 ||| (s.getHalfword 0x10ae#64).zeroExtend 64=.ofNat 64 z := by
    rw [Q,L,BitVec.or_comm,bv_or_shift_eq_add (Nat.mod_lt _ (by decide : 0<2^16)) (by decide) (by omega : (z/2^16)*2^16<2^64),Nat.mul_comm,Nat.mod_add_div]
  refine ⟨D,?_,?_⟩
  · rw [D];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    change z%2^64%2^32/2=(m.salt/(2*nodeBase))%2^32
    change m.salt/2^112<2^17 at Z
    dsimp [nodeBase,z];omega
  · apply supplies_of_slice
    have H4:=encode_slice valid (4 : Fin 10)
    change (encode r m).toNat/2^19896%2=z%2 at H4
    rw [L,BitVec.toNat_ofNat];exact H4.trans (by omega)
#print axioms salt_high
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev saltLoads (s : MachineState) := b2a14 (b2a0c s)

theorem load_salt_upper (s : MachineState) (pc : s.pc=0x2a0c#64) (base : s.getReg .x30=0xa07#64) :
    let a:=saltLoads s
    Steps signImage s 3 3 a ∧ a.pc=0x2a18#64 ∧ a.getReg .x14=s.getMem 0x10b0#64 ∧
       a.getReg .x15=(s.getHalfword 0x10ae#64).zeroExtend 64 ∧ a.getReg .x12=0#64 ∧
       RegsPreserved [.x12,.x14,.x15] s a ∧ ∀q,a.getMem q=s.getMem q := by
  let a:=b2a0c s
  have A:=b2a0c_steps s pc (by simp only [Result.obligs,b2a0cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base];decide)
  have B:=b2a14_steps a rfl (by change accessValid (s.getReg .x30+1703#64) 2=true;rw [base];decide)
  refine ⟨A.trans B,rfl,?_,?_,rfl,?_,fun _=>rfl⟩
  · change s.getMem (s.getReg .x30+1705#64)=_;rw [base];rfl
  · change (s.getHalfword (s.getReg .x30+1703#64)).zeroExtend 64=_;rw [base];rfl
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem store_salt_upper (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (pc : s.pc=0x2a0c#64)
    (base : s.getReg .x30=0xa07#64) (stk : s.getReg .x2=.ofNat 64 sp)
    (bounds : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m) (salt : saltAt s m.salt) :
    ∃ t,Steps signImage s 9 9 t ∧ t.pc=0x2a30#64 ∧ t.getReg .x12=0#64 ∧ t.getReg .x13=0x11ba0#64 ∧
       supplies (t.getReg .x15) (encode r m) 19896 1 ∧
       (∀q,t.getMem q=(s.setWord32 (highSlot sp 0) (.ofNat 32 (F5Caps2833.Wire.hi m 0))).getMem q) ∧
       RegsPreserved [.x12,.x13,.x14,.x15] s t := by
  let a:=saltLoads s
  let b:=b2a18 a
  obtain ⟨A,ap,hi,lo,zero,rg,mem⟩:=load_salt_upper s pc base
  have ⟨_,upper,bit⟩:=salt_high s r m valid salt
  have B:=b2a18_steps a ap (by trivial)
  have addr : b.getReg .x2+148#64=highSlot sp 0 := by
    change a.getReg .x2+148#64=_;rw [rg _ (by decide : Reg.x2∉[.x12,.x14,.x15]),stk]
    exact (BitVec.ofNat_add ..).symm
  have C:=b2a2c_steps b rfl (by
    change accessValid (b.getReg .x2+148#64) 4=true;rw [addr];simp [highSlot,accessValid,rangeValid,MEMORY_BYTES];omega)
  have cut (v : BitVec 32) : (v.signExtend 64).truncate 32=v := by
    apply BitVec.eq_of_getLsbD_eq;intro k hk;simp [BitVec.getElem_signExtend,hk,show k<64 by omega]
  have V : (b.getReg .x14).truncate 32=.ofNat 32 (F5Caps2833.Wire.hi m 0) := by
    change (((((a.getReg .x14 <<< 16) ||| a.getReg .x15).truncate 32 >>> 1).signExtend 64).truncate 32)=_
    rw [cut,hi,lo];exact upper
  refine ⟨b2a2c b,(A.trans B).trans C,rfl,zero,rfl,?_,?_,?_⟩
  · exact lo.symm ▸ bit
  · intro q;change (s.setWord32 (b.getReg .x2+148#64) ((b.getReg .x14).truncate 32)).getMem q=_
    rw [addr,V]
  · intro j h
    have old : (b2a2c b).getReg j=a.getReg j := by cases j <;> first | exact False.elim (h (by decide)) | rfl
    apply old.trans (rg j _)
    intro e;exact h ((by decide : ∀j : Reg,j∈[.x12,.x14,.x15] → j∈[.x12,.x13,.x14,.x15]) j e)
#print axioms store_salt_upper
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 24000

theorem bank_upper (xs : List Nat) (small : ∀x∈xs,x<B) : little xs < B^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have head:=small x (by simp)
    have tail:=ih (fun y h=>small y (by simp [h]))
    rw [little,List.length_cons,pow_succ,Nat.mul_comm (B^xs.length)]
    change x+4294967296*little xs < 4294967296*4294967296^xs.length
    change x<4294967296 at head
    change little xs<4294967296^xs.length at tail
    omega

theorem bank_digit (xs : List Nat) (j : Nat) (small : ∀x∈xs,x<B) :
    little xs/2^(32*j)%2^32=xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp [little,List.getD]
  | cons x xs ih =>
    have head:=small x (by simp)
    have tail:=fun y (h : y∈xs)=>small y (by simp [h])
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,little,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt head
    | succ j =>
      have power : (2:Nat)^(32*(j+1))=B*2^(32*j) := by
        rw [show 32*(j+1)=32+32*j by omega,pow_add]
      rw [little,power,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<B),
        Nat.div_eq_of_lt head,Nat.zero_add,ih j tail]
      rfl

theorem group_word {r : Bool} {m : Material} (valid : Valid r m) (g : Fin 5) (xs : List Nat)
    (value : plane r m (g.val+5)=little xs) (small : ∀x∈xs,x<B) (j bits : Nat)
    (fits : 32*j+bits≤width (g.val+5)) (size : bits≤32) :
    supplies (.ofNat 64 (xs.getD j 0)) (encode r m) (19897+545*g.val+32*j) bits := by
  have slice:=encode_slice valid (⟨g.val+5,by omega⟩ : Fin 10)
  have cut:=subslice (encode r m).toNat (offset (g.val+5)) (width (g.val+5)) (32*j) bits fits
  rw [slice,value] at cut
  apply supplies_of_slice
  change _/(2^(offset (g.val+5)+32*j))%2^bits=_
  rw [←cut,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : bits≤64)),
      ←bank_digit xs j small,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ size)]

theorem group_tail {r : Bool} {m : Material} (valid : Valid r m) (g : Fin 5) (xs : List Nat)
    (value : plane r m (g.val+5)=little xs) (small : ∀x∈xs,x<B) (j : Nat)
    (afterBank : 32*xs.length≤j) (fits : j<width (g.val+5)) :
    (encode r m).getLsbD (19897+545*g.val+j)=false := by
  have slice:=encode_slice valid (⟨g.val+5,by omega⟩ : Fin 10)
  have cut:=subslice (encode r m).toNat (offset (g.val+5)) (width (g.val+5)) j 1 (by omega : j+1≤width (g.val+5))
  rw [slice,value] at cut
  have U:=bank_upper xs small
  have P : B^xs.length≤2^j := by
    change (2^32)^xs.length≤(2:Nat)^j
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) afterBank
  rw [Nat.div_eq_of_lt (U.trans_le P)] at cut
  have s : supplies (0#64) (encode r m) (offset (g.val+5)+j) 1 :=
    supplies_of_slice (by simpa using cut.symm)
  simpa only [offset,Nat.add_zero,BitVec.getLsbD_zero,Bool.false_eq] using (s 0 (by decide)).symm

#print axioms group_word
#print axioms group_tail
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
structure Config where
  entry : Word
  exit : Word
  pos : Reg
  bits : Reg
  value : Reg
  ones : Reg
  eight : Reg
  take : Reg
  offset : Reg
  wordData : Bool
  scratch : List Reg

def Config.address (v : Config) (s : MachineState) := BinOp.eval (.w .srl) (s.getReg v.pos) 3+80

def Config.takeMask (v : Config) (s : MachineState) : Word :=
  BinOp.eval (.w .sll) (s.getReg v.ones) (s.getReg v.take) ^^^ 0xffffffffffffffff#64

def Config.shiftOp (v : Config) (wide narrow : BinOp) := if v.wordData then narrow else wide
def Config.emission (v : Config) (s : MachineState) : Word :=
  BinOp.eval (v.shiftOp .sll (.w .sll)) (s.getReg v.value &&& v.takeMask s) (s.getReg v.offset)
def Config.newValue (v : Config) (s : MachineState) : Word :=
  BinOp.eval (v.shiftOp .srl (.w .srl)) (s.getReg v.value) (s.getReg v.take)
def Config.newBits (v : Config) (s : MachineState) : Word :=
  BinOp.eval (.w .sub) (s.getReg v.bits) (s.getReg v.take)
def Config.stored (v : Config) (s : MachineState) : MachineState :=
  s.setByte (v.address s) (((s.getByte (v.address s)).zeroExtend 64 ||| v.emission s).truncate 8)

def Config.changes (v : Config) := v.pos::v.bits::v.value::v.take::v.offset::v.scratch
end ShrincsGolfCandidate.Caps2833.WirePut
end
