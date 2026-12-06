import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Body00
import ShrincsGolfCandidate.Caps2833.WireQuotaABI
import ShrincsGolfCandidate.Caps2833.WireTables
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Fixed (p : Nat) (r : Bool) (s : MachineState) : Prop where
  stack : s.getReg .x2=.ofNat 64 p
  out : s.getReg .x11=0x1c1068#64
  bankBefore : s.getReg .x12=.ofNat 64 (p+36)
  lowMask : s.getReg .x13=0xffffffff#64
  fallback : s.getReg .x14=0xb60#64
  stride : s.getReg .x6=96#64
  bitBase : s.getReg .x7=19328#64
  capBase : s.getReg .x28=.ofNat 64 (0xffd688+64*routeN r)
  fields : s.getReg .x29=0x1c1020#64
  count : s.getReg .x30=4#64
  tableRow : s.getReg .x17=.ofNat 64 (16*routeN r)
  divisorBase : s.getReg .x31=.ofNat 64 (0xffc4b4+16*routeN r)
  bank : s.getReg .x8=.ofNat 64 (p+40)
  lastWord : s.getReg .x9=354#64

abbrev startState (s : MachineState) := b23d8 (b23bc (b239c (b2388 s)))

theorem startup (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) (atS : Input p r raw s) :
    let t:=startState s
    Steps verifyImage s 22 22 t ∧ t.pc=0x23f4#64 ∧ t.getReg .x5=0#64 ∧
      t.getReg .x20=.ofNat 64 (width raw) ∧ t.getReg .x16=.ofNat 64 (width raw) ∧
      Fixed p r t ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2388 s
  let b:=b239c a
  let c:=b23bc b
  have ⟨floor,ceil,al,pc,stack,out,before,mask,src,size,wide,lengthC,stride,area,addr,header,bank,route,offset,table,bytes,nodes⟩:=atS
  have base : s.getReg .x2+8#64=.ofNat 64 (p+8) := by rw [stack];exact (BitVec.ofNat_add ..).symm
  have A:=b2388_steps s pc (by
    simp only [Result.obligs,b2388Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [base];simp [accessValid,rangeValid,MEMORY_BYTES];omega)
  have B:=b239c_steps a rfl (by trivial)
  have C:=b23bc_steps b rfl (by trivial)
  have D:=b23d8_steps c rfl (by trivial)
  have r10 : a.getReg .x10=.ofNat 64 (routeN r) := by
    change ((s.getMem (s.getReg .x2+8#64) <<< 32) >>> 32)=_
    rw [base,route];cases r <;> decide
  refine ⟨((A.trans B).trans C).trans D,rfl,rfl,size,size,?_,rfl,rfl,fun _=>rfl⟩
  refine ⟨stack,out,before,mask,src,rfl,rfl,?_,rfl,rfl,?_,?_,?_,rfl⟩
  · change (a.getReg .x10 <<< 6)+0xffd688#64=_;rw [r10];cases r <;> decide
  · change a.getReg .x10 <<< 4=_;rw [r10];cases r <;> decide
  · change (a.getReg .x10 <<< 4)+0xffc4b4#64=_;rw [r10];cases r <;> decide
  · change s.getReg .x2+40#64=_;rw [stack];exact (BitVec.ofNat_add ..).symm
#print axioms startup
end ShrincsGolfCandidate.Caps2833.WireQuota
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Read
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePath
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
inductive Kind where | low | look | read | merge | high
def block : Kind → Block
  | .low => ⟨9212#64,[0x00f507b3#32,0x0067da9b#32,0x003a9793#32,0x0507b783#32,0x02057993#32,0x00a7d933#32,0x02098463#32]⟩
  | .look => ⟨9240#64,[0x001a8a93#32,0x009a9663#32]⟩
  | .read => ⟨9256#64,[0x003a9a93#32,0x050aba83#32]⟩
  | .merge => ⟨9264#64,[0x413007bb#32,0x00fa97b3#32,0x01278933#32]⟩
  | .high => ⟨9276#64,[0x00750533#32,0x0065551b#32,0x00351513#32,0x05053a83#32]⟩
theorem kindAt (k : Kind) : CodeAt verifyImage (block k).pc (block k).code := by
  cases k
  · exact Verify.Code.codeAt 1279 (block .low).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1286 (block .look).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1290 (block .read).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1292 (block .merge).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1295 (block .high).code (by decide) (by decide +kernel)

def kinds (i : Nat) : List Kind := [.low] ++ (if i%2=0 then [] else [.look,.read,.merge]) ++ [.high]
def seed (i : Nat) : SymState := {SymState.init with regs:={RegFile.init with
  r7:=.c 19328,r9:=.c 354,r10:=.c (.ofNat 64 (96*i)),r15:=.c 19264}}
def path (i : Nat) := (kinds i).map block
def fixed (i : Nat) : Option Result := do
  let c ← walk {} 0x244c (path i) (seed i)
  if c.guards.all WireRows.guardOK then some ⟨c.st,.c 0x244c,.endOfCode,c.steps,c.cycles⟩ else none
theorem computed {i : Nat} {t : Result} (e : fixed i=some t) (s : MachineState) (obs : t.obligs s) :
    Steps verifyImage ((seed i).toState s 0x23fc) t.steps t.cycles (t.toState s) := by
  unfold fixed at e
  cases h : walk {} 0x244c (path i) (seed i) with
  | none => rw [h] at e;cases e
  | some z =>
    rw [h] at e
    change (if z.guards.all WireRows.guardOK then some ⟨z.st,.c 0x244c,.endOfCode,z.steps,z.cycles⟩ else none)=some t at e
    by_cases ok : z.guards.all WireRows.guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at e;subst t
      have K (a : E×Word) (ha : a∈z.guards) := WireRows.guard_sound (List.all_eq_true.mp ok a ha) s
      have V {b : Block} (hb : b∈path i) : CodeAt verifyImage b.pc b.code := by
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb;exact kindAt j
      exact (sound {} verifyImage s 0x244c _ _ _ h (fun _ m=>V m) ((Oblig.all_iff _ _).mp obs) K).1
    · rw [if_neg ok] at e;cases e

def Inputs (i : Nat) (s : MachineState) := s.pc=0x23fc#64 ∧ s.getReg .x7=19328 ∧ s.getReg .x9=354 ∧
  s.getReg .x10=.ofNat 64 (96*i) ∧ s.getReg .x15=19264
theorem seed_eq {s : MachineState} {i : Nat} (h : Inputs i s) : (seed i).toState s 0x23fc=s := by
  obtain ⟨pc,a,b,c,d⟩:=h
  apply MachineState.ext' (a:=(seed i).toState s 0x23fc) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext reg
  cases reg <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm
def changed : List Reg := [.x10,.x15,.x18,.x19,.x21]
def Part (i : Nat) := ∀s : MachineState,Inputs i s → ∃ t k,
    Steps verifyImage s k k t ∧ k≤18 ∧ t.pc=0x244c#64 ∧
    t.getReg .x18=WireLow.merged s (19264+96*i) 64 ∧
    t.getReg .x21 >>> ((t.getReg .x19).toNat%64)=WireLow.merged s (19328+96*i) 32 ∧
    RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q

theorem join_shift (a b : Word) : (a <<< 32) + (b >>> 32)=(a <<< 32) ||| (b >>> 32) := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq;intro n hn
  by_cases small : n<32
  · simp [BitVec.getLsbD_shiftLeft,small,show ¬32≤n by omega]
  · have beyond : b.getLsbD (n+32)=false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,Nat.add_comm] <;> exact fun _ _ _=>beyond
end ShrincsGolfCandidate.Caps2833.WireQuota.Read
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Read
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePath
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
shrincs_block read0 := fixed 0
theorem at0 : Part 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 0).toState s 0x23fc) 11 11 (read0.res.toState s) := computed read0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,?_,?_,fun _=>rfl⟩
  · change BinOp.eval .srl (s.getMem 2488) 0 = _
    simp only [BinOp.eval]
    rw [show (0 : Word).toNat % 64 = 0 from (by decide)]
    rfl
  · rfl
  · intro j h
    have same : (read0.res.toState s).getReg j=((seed 0).toState s 0x23fc).getReg j := by
      cases j <;> first | exact False.elim (h (by decide)) | rfl
    rw [seed_eq arg] at same;exact same
shrincs_block read1 := fixed 1
theorem at1 : Part 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 1).toState s 0x23fc) 18 18 (read1.res.toState s) := computed read1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,18,st,by decide,rfl,?_,?_,?_,fun _=>rfl⟩
  · change BinOp.eval .add (BinOp.eval .sll (s.getMem 2504) 18446744073709551584) (BinOp.eval .srl (s.getMem 2496) 96) = _
    simp only [BinOp.eval]
    rw [show (18446744073709551584 : Word).toNat % 64 = 32 from (by decide),show (96 : Word).toNat % 64 = 32 from (by decide),join_shift]
    rfl
  · rfl
  · intro j h
    have same : (read1.res.toState s).getReg j=((seed 1).toState s 0x23fc).getReg j := by
      cases j <;> first | exact False.elim (h (by decide)) | rfl
    rw [seed_eq arg] at same;exact same
shrincs_block read2 := fixed 2
theorem at2 : Part 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 2).toState s 0x23fc) 11 11 (read2.res.toState s) := computed read2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,?_,?_,fun _=>rfl⟩
  · change BinOp.eval .srl (s.getMem 2512) 192 = _
    simp only [BinOp.eval]
    rw [show (192 : Word).toNat % 64 = 0 from (by decide)]
    rfl
  · rfl
  · intro j h
    have same : (read2.res.toState s).getReg j=((seed 2).toState s 0x23fc).getReg j := by
      cases j <;> first | exact False.elim (h (by decide)) | rfl
    rw [seed_eq arg] at same;exact same
shrincs_block read3 := fixed 3
theorem at3 : Part 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 3).toState s 0x23fc) 18 18 (read3.res.toState s) := computed read3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,18,st,by decide,rfl,?_,?_,?_,fun _=>rfl⟩
  · change BinOp.eval .add (BinOp.eval .sll (s.getMem 2528) 18446744073709551584) (BinOp.eval .srl (s.getMem 2520) 288) = _
    simp only [BinOp.eval]
    rw [show (18446744073709551584 : Word).toNat % 64 = 32 from (by decide),show (288 : Word).toNat % 64 = 32 from (by decide),join_shift]
    rfl
  · rfl
  · intro j h
    have same : (read3.res.toState s).getReg j=((seed 3).toState s 0x23fc).getReg j := by
      cases j <;> first | exact False.elim (h (by decide)) | rfl
    rw [seed_eq arg] at same;exact same
theorem four (i : Fin 4) : Part i.val := by fin_cases i <;> first | exact at0 | exact at1 | exact at2 | exact at3
#print axioms four
end ShrincsGolfCandidate.Caps2833.WireQuota.Read
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Read
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

private def words : List (BitVec 32) := [0x02628533#32,0x02013783#32]
private theorem words_at : CodeAt verifyImage 0x23f4#64 words :=
  Verify.Code.codeAt 1277 words (by decide) (by decide +kernel)
shrincs_block pre := symRun {} words 0x23f4 2

theorem enter (s : MachineState) (p : Nat) (i : Fin 4) (r : Bool)
    (pc : s.pc=0x23f4#64) (base : Fixed p r s) (idx : s.getReg .x5=.ofNat 64 i.val)
    (off : s.getMem (.ofNat 64 (p+32))=19264) (cap : p≤0xe00000) (al : p%8=0) :
    ∃ t,Steps verifyImage s 2 5 t ∧ Inputs i.val t ∧ RegsPreserved [.x10,.x15] s t ∧ ∀a,t.getMem a=s.getMem a := by
  have addr : s.getReg .x2 + 32#64=.ofNat 64 (p+32) := by
    rw [base.stack];exact (BitVec.ofNat_add ..).symm
  have m : accessValid (s.getReg .x2 + 32#64) 8=true := by
    rw [addr];simp [accessValid,rangeValid,MEMORY_BYTES];omega
  have st:=symRun_sound pre words_at s pc (by
    simp only [Result.obligs,pre.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    first | exact m | exact ⟨m,trivial⟩ | trivial)
  refine ⟨_,st,⟨rfl,base.bitBase,base.lastWord,?_,?_⟩,?_,fun _=>rfl⟩
  · change s.getReg .x5*s.getReg .x6=_
    rw [idx,base.stride];fin_cases i <;> decide
  · change s.getMem _=_
    exact (congrArg s.getMem addr).trans off
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem field (s : MachineState) (p : Nat) (i : Fin 4) (r : Bool) (raw : Raw) (bytes : wireAt s raw)
    (pc : s.pc=0x23f4#64) (base : Fixed p r s) (idx : s.getReg .x5=.ofNat 64 i.val)
    (off : s.getMem (.ofNat 64 (p+32))=19264) (cap : p≤0xe00000) (al : p%8=0) :
    let q:=(assemble r (readPlane raw)).quotients i
    let hi:=Radix.digit (tailRad r) (readPlane raw 9) (29+i.val)
    ∃ (t : MachineState) (n c : Nat),Steps verifyImage s n c t ∧ c≤23 ∧ t.pc=0x244c#64 ∧
       (t.getReg .x18).toNat=q%2^64 ∧
       (((t.getReg .x21 >>> ((t.getReg .x19).toNat%64)).truncate 32).toNat)+2^32*hi=q/2^64 ∧
       RegsPreserved changed s t ∧ ∀a,t.getMem a=s.getMem a := by
  intro q hi
  obtain ⟨x,st,xi,rx,mx⟩:=enter s p i r pc base idx off cap al
  obtain ⟨t,k,xt,kc,tp,lo,mid,rt,mt⟩:=four i x xi
  have XB : wireAt x raw := raw_of_scratch (b:=0x3000) (by decide) bytes (fun a _=>mx a)
  have ⟨A,B⟩:=WireScalar.quotient_words XB r i
  have pos : 19328+96*i.val=19264+96*i.val+64 := by omega
  refine ⟨t,_,_,st.trans xt,by omega,tp,?_,?_,?_,fun a=>(mt a).trans (mx a)⟩
  · exact (congrArg BitVec.toNat lo).trans A
  · rw [mid,pos];exact B
  · intro j h;exact (rt j h).trans (rx j (by cases j <;> first | decide | exact (h (by decide)).elim))
#print axioms field
end ShrincsGolfCandidate.Caps2833.WireQuota.Read
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV Verify.Parameters
set_option autoImplicit false
set_option maxHeartbeats 230000

theorem qtable (r : Bool) (i : Fin 4) (s : MachineState) (ro : constantsAt verifyImage s) :
    let a:=BitVec.ofNat 64 (0xffc4b4+16*routeN r+4*i.val)
    let b:=BitVec.ofNat 64 (0xffd688+64*routeN r+16*i.val)
    accessValid a 4=true ∧
    (s.getWord32 a).toNat=qHigh r i.val ∧
    (s.getMem b).toNat=qCap r i%2^64 ∧ (s.getMem (b+8)).toNat=qCap r i/2^64 ∧
    accessValid b 8=true ∧ accessValid (b+8) 8=true := by
  intro a b
  have E : Verify.Initial.ReadOnly s := by
    intro j hj
    have H : j<verifyData.length := by simpa only [verifyData_length] using hj
    have T:=ro j H
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 j)=verifyData.getD j 0 at T
    rw [verify_dataBase] at T;exact T
  have ⟨av,_,bl,bh⟩:=qtables E r i
  have addrs : a=address (424820+4*qIndex r i) ∧ b=address (429384+16*qIndex r i) ∧
      b+8=address (429392+16*qIndex r i) ∧ accessValid a 4=true ∧ accessValid b 8=true ∧ accessValid (b+8) 8=true := by
    dsimp only [a,b];cases r <;> fin_cases i <;> decide +kernel
  exact ⟨addrs.2.2.2.1,addrs.1 ▸ av,addrs.2.1 ▸ bl,addrs.2.2.1 ▸ bh,addrs.2.2.2.2⟩

theorem qbounded (r : Bool) (i : Fin 4) : 0<qHigh r i.val ∧ qHigh r i.val<2^32 ∧ qCap r i<2^128 := by
  cases r <;> fin_cases i <;> decide +kernel
#print axioms qtable
end ShrincsGolfCandidate.Caps2833.WireQuota
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
def changed : List Reg := [.x10,.x15,.x19,.x21,.x22]
abbrev midWord (s : MachineState) := s.getReg .x21 >>> ((s.getReg .x19).toNat%64)
abbrev addr (r : Bool) (i : Fin 4) := BitVec.ofNat 64 (0xffd688+64*routeN r+16*i.val)

theorem high_value (h : Nat) (w : Word) (room : h<2^32) :
    (((BitVec.ofNat 64 h <<< 32) ||| (w &&& 0xffffffff#64))).toNat=(w.truncate 32).toNat+2^32*h := by
  simp only [BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_shiftLeft,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
  rw [show (0xffffffff#64).toNat=2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : h<2^64)]
  have fit : h <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  rw [Nat.mod_eq_of_lt fit,←Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32)),Nat.shiftLeft_eq]
  omega

theorem head (s : MachineState) (r : Bool) (i : Fin 4)
    (pc : s.pc=0x24e4#64) (idx : s.getReg .x5=.ofNat 64 i.val) (capBase : s.getReg .x28=.ofNat 64 (0xffd688+64*routeN r))
    (rom : constantsAt verifyImage s) :
    let a:=b24e4 s
    Steps verifyImage s 4 4 a ∧ a.pc=0x24f4#64 ∧ a.getReg .x15=midWord s ∧ a.getReg .x19=.ofNat 64 (16*i.val) ∧
        a.getReg .x21=addr r i ∧ (a.getReg .x22).toNat=qCap r i/2^64 ∧
        RegsPreserved [.x15,.x19,.x21,.x22] s a ∧ ∀j,a.getMem j=s.getMem j := by
  intro a
  obtain ⟨_,_,_,hi,_,valid⟩:=qtable r i s rom
  have pos : s.getReg .x5 <<< (4 : Nat)=.ofNat 64 (16*i.val) := by rw [idx];fin_cases i <;> decide
  have loc : s.getReg .x28+(s.getReg .x5 <<< (4 : Nat))=addr r i := by
    rw [pos,capBase];exact (BitVec.ofNat_add ..).symm
  have st:=b24e4_steps s pc (by
    simp only [Result.obligs,b24e4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    exact (congrArg (fun x=>accessValid (x+8) 8) loc).trans valid)
  refine ⟨st,rfl,rfl,pos,loc,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (s.getMem ((s.getReg .x28+(s.getReg .x5 <<< (4 : Nat)))+8)).toNat=_
  rw [loc];exact hi

theorem make_high (s : MachineState) (q cap h : Nat) (pc : s.pc=0x24f4#64) (carry : s.getReg .x10=.ofNat 64 h)
    (mask : s.getReg .x13=0xffffffff#64) (room : h<2^32) (field : ((s.getReg .x15).truncate 32).toNat+2^32*h=q/2^64)
    (limit : (s.getReg .x22).toNat=cap/2^64) :
    let b:=b24f4 s
    Steps verifyImage s 4 4 b ∧ b.pc=(if cap/2^64<q/2^64 then 0x228c#64 else 0x2504#64) ∧
    (b.getReg .x10).toNat=q/2^64 ∧ RegsPreserved [.x10,.x15] s b ∧ ∀a,b.getMem a=s.getMem a := by
  intro b
  have value : ((s.getReg .x10 <<< (32 : Nat)) ||| (s.getReg .x15 &&& s.getReg .x13)).toNat=q/2^64 := by
    rw [carry,mask];exact (high_value h _ room).trans field
  refine ⟨b24f4_steps s pc (by trivial),?_,value,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (if BitVec.ult (s.getReg .x22) ((s.getReg .x10 <<< (32 : Nat)) ||| (s.getReg .x15 &&& s.getReg .x13)) then _ else _)=_
  simp only [BitVec.ult,limit,value,decide_eq_true_eq,E.eval]
#print axioms head
#print axioms make_high
end ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem tie_low (s : MachineState) (q cap : Nat) (pc : s.pc=0x2508#64) (tie : q/2^64=cap/2^64)
    (lo : (s.getReg .x18).toNat=q%2^64) (lim : (s.getMem (s.getReg .x21)).toNat=cap%2^64)
    (ok : accessValid (s.getReg .x21) 8=true) :
    ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤3 ∧
       t.pc=(if q<cap then 0x23e0#64 else 0x228c#64) ∧ RegsPreserved [.x15] s t ∧ ∀j,t.getMem j=s.getMem j := by
  let a:=b2508 s
  have A:=b2508_steps s pc (by
    simp only [Result.obligs,b2508Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero];exact ok)
  have ap : a.pc=(if q%2^64<cap%2^64 then 0x23e0#64 else 0x2510#64) := by
    simp only [a,Result.toState_pc,b2508Sym.res,E.eval,CmpOp.eval,BitVec.ult,lo,lim,decide_eq_true_eq]
  by_cases lt : q<cap
  · rw [if_pos lt]
    rw [if_pos (show q%2^64<cap%2^64 by omega)] at ap
    exact ⟨_,2,A,by decide,ap,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg lt]
    rw [if_neg (show ¬q%2^64<cap%2^64 by omega)] at ap
    have B:=b2510_steps a ap (by trivial)
    refine ⟨_,3,A.trans B,by decide,rfl,?_,fun _=>rfl⟩
    intro j h;cases j <;> first | exact (h (by decide)).elim | rfl

theorem check_low (s : MachineState) (q cap : Nat) (pc : s.pc=0x2504#64) (le : q/2^64≤cap/2^64)
    (hi : (s.getReg .x10).toNat=q/2^64) (hlim : (s.getReg .x22).toNat=cap/2^64)
    (lo : (s.getReg .x18).toNat=q%2^64) (lim : (s.getMem (s.getReg .x21)).toNat=cap%2^64)
    (ok : accessValid (s.getReg .x21) 8=true) :
    ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤4 ∧
       t.pc=(if q<cap then 0x23e0#64 else 0x228c#64) ∧ RegsPreserved [.x15] s t ∧ ∀j,t.getMem j=s.getMem j := by
  let a:=b2504 s
  have A:=b2504_steps s pc (by trivial)
  by_cases eq : s.getReg .x10=s.getReg .x22
  · have ap : a.pc=0x2508#64 := by simp [a,Result.toState_pc,b2504Sym.res,E.eval,CmpOp.eval,eq]
    obtain ⟨t,n,atT,bound,tp,rt,mt⟩:=tie_low a q cap ap (hi.symm.trans ((congrArg BitVec.toNat eq).trans hlim)) lo lim ok
    exact ⟨_,_,A.trans atT,by omega,tp,fun j h=>(rt j h).trans (by cases j <;> rfl),mt⟩
  · have ap : a.pc=0x23e0#64 := by simp [a,Result.toState_pc,b2504Sym.res,E.eval,CmpOp.eval,eq]
    have lt : q<cap := by
      have N : q/2^64≠cap/2^64 := fun e=>eq (BitVec.eq_of_toNat_eq (hi.trans (e.trans hlim.symm)))
      omega
    exact ⟨_,1,A,by decide,by rw [if_pos lt];exact ap,fun j _=>by cases j <;> rfl,fun _=>rfl⟩

#print axioms check_low
end ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
theorem compare (s : MachineState) (p : Nat) (r : Bool) (i : Fin 4) (q h : Nat)
    (pc : s.pc=0x24e4#64) (idx : s.getReg .x5=.ofNat 64 i.val) (base : Fixed p r s)
    (carry : s.getReg .x10=.ofNat 64 h) (room : h<2^32) (lo : (s.getReg .x18).toNat=q%2^64)
    (mid : ((midWord s).truncate 32).toNat+2^32*h=q/2^64) (rom : constantsAt verifyImage s) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤12 ∧
       t.pc=(if q<qCap r i then 0x23e0#64 else 0x228c#64) ∧ (t.getReg .x10).toNat=q/2^64 ∧
       t.getReg .x19=.ofNat 64 (16*i.val) ∧ RegsPreserved changed s t ∧ ∀j,t.getMem j=s.getMem j := by
  let a:=b24e4 s
  let b:=b24f4 a
  obtain ⟨A,ap,am,ai,addrA,hi,ra,ma⟩:=head s r i pc idx base.capBase rom
  obtain ⟨B,bp,val,rb,mb⟩:=make_high a q (qCap r i) h ap ((ra _ (by decide)).trans carry)
    ((ra _ (by decide)).trans base.lowMask) room (by rw [am];exact mid) hi
  have H (j) (hr : j∉changed) : b.getReg j=s.getReg j :=
    (rb j (by cases j <;> first | decide | exact (hr (by decide)).elim)).trans
      (ra j (by cases j <;> first | decide | exact (hr (by decide)).elim))
  have M (j) : b.getMem j=s.getMem j := (mb j).trans (ma j)
  have bi : b.getReg .x19=.ofNat 64 (16*i.val) := (rb _ (by decide)).trans ai
  by_cases exceeds : qCap r i/2^64<q/2^64
  · rw [if_pos exceeds] at bp
    rw [if_neg (show ¬ q<qCap r i by omega)]
    exact ⟨b,8,A.trans B,by decide,bp,val,bi,H,M⟩
  · rw [if_neg exceeds] at bp
    have ⟨_,_,capLow,_,capOK,_⟩:=qtable r i s rom
    have badr : b.getReg .x21=addr r i := (rb _ (by decide)).trans addrA
    obtain ⟨t,c,C,hc,tp,rt,mt⟩:=check_low b q (qCap r i) bp (by omega) val
      ((congrArg BitVec.toNat (rb _ (by decide))).trans hi)
      ((congrArg BitVec.toNat (H _ (by decide))).trans lo) (by rw [badr,M];exact capLow) (by rw [badr];exact capOK)
    refine ⟨t,_,(A.trans B).trans C,by omega,tp,(congrArg BitVec.toNat (rt _ (by decide))).trans val,
       (rt _ (by decide)).trans bi,?_,fun j=>(mt j).trans (M j)⟩
    intro j h;exact (rt j (by cases j <;> first | decide | exact (h (by decide)).elim)).trans (H j h)
#print axioms compare
end ShrincsGolfCandidate.Caps2833.WireQuota.Cmp
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Div
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

theorem test (s : MachineState) (k : Fin 20) (pc : s.pc=0x244c#64) (len : s.getReg .x20=.ofNat 64 k.val) :
    let a:=b244c s
    Steps verifyImage s 2 2 a ∧ a.pc=(if k.val=0 then 0x24e0#64 else 0x2454#64) ∧
    a.getReg .x10=.ofNat 64 k.val ∧ RegsPreserved [.x10] s a ∧ ∀q,a.getMem q=s.getMem q := by
  intro a
  refine ⟨b244c_steps s pc (by trivial),?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · simp only [a,Result.toState_pc,b244cSym.res,E.eval,len]
    fin_cases k <;> decide
  · change BinOp.eval (.w .add) (s.getReg .x20) 0=(BitVec.ofNat 64 k.val)
    rw [len];fin_cases k <;> decide

theorem position (s : MachineState) (i : Fin 4) (r : Bool)
    (pc : s.pc=0x2454#64) (idx : s.getReg .x5=.ofNat 64 i.val)
    (base : s.getReg .x31=.ofNat 64 (0xffc4b4+16*routeN r)) :
    let a:=b2454 s
    Steps verifyImage s 2 2 a ∧ a.pc=0x245c#64 ∧
      a.getReg .x10=.ofNat 64 (0xffc4b4+16*routeN r+4*i.val) ∧
      RegsPreserved [.x10] s a ∧ ∀q,a.getMem q=s.getMem q := by
  intro a
  refine ⟨b2454_steps s pc (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change s.getReg .x31+(s.getReg .x5 <<< (2 : Nat))=_
  rw [idx,base];cases r <;> fin_cases i <;> decide

theorem prep (s : MachineState) (i : Fin 4) (r : Bool) (k : Fin 20)
    (pc : s.pc=0x2454#64) (idx : s.getReg .x5=.ofNat 64 i.val)
    (base : s.getReg .x31=.ofNat 64 (0xffc4b4+16*routeN r))
    (len : s.getReg .x20=.ofNat 64 k.val) (rom : constantsAt verifyImage s) :
    ∃ (x : MachineState), Steps verifyImage s 6 6 x ∧ x.pc=0x246c#64 ∧
       x.getReg .x20=.ofNat 64 (4*k.val) ∧ x.getReg .x10=0#64 ∧ x.getReg .x16=.ofNat 64 (qHigh r i.val) ∧
       RegsPreserved [.x10,.x16,.x20] s x ∧ ∀q,x.getMem q=s.getMem q := by
  let a:=b2454 s
  let b:=b245c a
  let c:=b2460 b
  have ⟨A,ap,adr,ra,ma⟩:=position s i r pc idx base
  have ⟨valid,table,_,_,_,_⟩:=qtable r i s rom
  have addr : a.getReg .x10+signExtend12 0#12=.ofNat 64 (0xffc4b4+16*routeN r+4*i.val) := by
    change a.getReg .x10+0#64=_;rw [BitVec.add_zero];exact adr
  have B:=b245c_steps a ap (by rw [addr];exact valid)
  have bp : b.pc=0x2460#64 := rfl
  have C:=b2460_steps b bp (by trivial)
  have D:=b2464_steps c rfl (by trivial)
  refine ⟨_,((A.trans B).trans C).trans D,rfl,?_,rfl,?_,?_,fun _=>rfl⟩
  · change (s.getReg .x20 <<< (32 : Nat)) >>> (30 : Nat)=_
    rw [len];fin_cases k <;> decide
  · change ((a.getWord32 (a.getReg .x10+signExtend12 0#12)).zeroExtend 64)=_
    rw [addr,getWord32_congr _ _ ma]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,table]
  · intro j h
    cases j <;> first | exact (h (by decide)).elim | rfl
#print axioms prep
end ShrincsGolfCandidate.Caps2833.WireQuota.Div
end
