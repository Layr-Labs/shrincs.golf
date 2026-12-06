import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Body00
import ShrincsGolfCandidate.Caps2833.KeygenRodata

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field1
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev mods : List Reg := [.x10,.x14,.x15]
theorem write (s:MachineState)(p:Nat)(r:Bool)(bs rem:Fin 4→Nat)(val:Nat)(pc:s.pc=0x2748#64)
    (h:Source s p r bs rem)(stack:s.getReg .x2=word p)(out:s.getReg .x11=0x1c1068#64)
    (tab:s.getReg .x13=word (tableAddr r))(dig:s.getReg .x10=word val)(small:val≤185)(prior:s.getReg .x16=word (bs 1))(incr:bs 1<bs 2) :
 ∃t,Steps verifyImage s 10 13 t ∧ t.pc=0x2770#64 ∧ RegsPreserved mods s t ∧
  FieldWrite s t 1 (rem 1+bucket r 1*val) ∧ t.getReg .x10=word (bs 2-bs 1-1) ∧ t.getReg .x14=word (bs 2):=by
  let s1:=b2748 s
  have p0:s.getReg .x13+signExtend12 4#12=word (tableAddr r+4*(1:Fin 4).val):=by rw [tab];exact (BitVec.ofNat_add ..).symm
  have step0:=b2748_steps s pc (by rw [p0];exact tableSlot r 1)
  have g0:s1.getReg .x14=word (bucket r 1):=by
    change ((s.getWord32 _).zeroExtend 64)=_
    rw [p0,(show s.getWord32 (word (tableAddr r+4*(1:Fin 4).val))=s.getWord32 (word (tableAddr r+4*(1:Fin 4).val)) from rfl),h.table 1]
    exact half _ (by have:=size_bucket r 1;omega)
  have pc0:s1.pc=0x274c#64:=by change s.pc+4#64=_;rw [pc];rfl
  let s2:=b274c s1
  have step1:=b274c_steps s1 pc0 (by trivial)
  have g1:s2.getReg .x10=word val <<< 32:=by change s1.getReg .x10 <<< 32=_;rw [(show s1.getReg .x10=s.getReg .x10 from rfl).trans dig]
  have pc1:s2.pc=0x2750#64:=rfl
  let s3:=b2750 s2
  have p2:s2.getReg .x2+signExtend12 140#12=word (p+136+4*(1:Fin 4).val):=by rw [(show s2.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step2:=b2750_steps s2 pc1 (by rw [p2];exact areaSlot p h.upper h.align 140 (by decide) (by decide))
  have g2:s3.getReg .x15=word (rem 1):=by
    change ((s2.getWord32 _).zeroExtend 64)=_
    rw [p2,(show s2.getWord32 (word (p+136+4*(1:Fin 4).val))=s.getWord32 (word (p+136+4*(1:Fin 4).val)) from rfl),h.rems 1]
    exact half _ (by have:=h.limited 1;have:=size_bucket r 1;omega)
  have pc2:s3.pc=0x2754#64:=by change s2.pc+4#64=_;rw [pc1];rfl
  let s4:=b2754 s3
  have step3:=b2754_steps s3 pc2 (by trivial)
  have g3:s4.getReg .x10=word (bucket r 1*val):=by
    change s3.getReg .x14*(s3.getReg .x10 >>>32)=_;rw [(show s3.getReg .x10=s2.getReg .x10 from rfl).trans g1,(show s3.getReg .x14=s1.getReg .x14 from rfl).trans g0,WireChoose.truncate_counter _ (by omega)];rw [wordMul]
  have pc3:s4.pc=0x275c#64:=rfl
  let s5:=b275c s4
  have p4:s4.getReg .x2+signExtend12 128#12=word (p+120+4*(2:Fin 4).val):=by rw [(show s4.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step4:=b275c_steps s4 pc3 (by rw [p4];exact areaSlot p h.upper h.align 128 (by decide) (by decide))
  have g4:s5.getReg .x14=word (bs 2):=by
    change ((s4.getWord32 _).signExtend 64)=_
    rw [p4,(show s4.getWord32 (word (p+120+4*(2:Fin 4).val))=s.getWord32 (word (p+120+4*(2:Fin 4).val)) from rfl),h.bar 2]
    exact signedNat _ (by have:=h.small 2;omega)
  have pc4:s5.pc=0x2760#64:=by change s4.pc+4#64=_;rw [pc3];rfl
  let s6:=b2760 s5
  have step5:=b2760_steps s5 pc4 (by simp [Result.obligs,b2760Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(show s5.getReg .x11=s.getReg .x11 from rfl).trans out] <;> decide)
  have pc5:s6.pc=0x2770#64:=rfl
  have address:s5.getReg .x11+24#64=outAddr 1:=by rw [(show s5.getReg .x11=s.getReg .x11 from rfl).trans out];rfl
  have value:s5.getReg .x10+s5.getReg .x15=word (rem 1+bucket r 1*val):=by rw [(show s5.getReg .x10=s4.getReg .x10 from rfl).trans g3,(show s5.getReg .x15=s3.getReg .x15 from rfl).trans g2,wordAdd,Nat.add_comm]
  have writeMem (x:Word):s6.getMem x=(s5.setMem (outAddr 1) (word (rem 1+bucket r 1*val))).getMem x:=by
    simp only [s6,b2760,Result.toState_getMem,b2760Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get]
    change (if x=s5.getReg .x11+24#64 then s5.getReg .x10+s5.getReg .x15 else s5.getMem x)=_
    by_cases eq:x=outAddr 1
    · have hp:=eq.trans address.symm;rw [if_pos hp,eq,MachineState.getMem_setMem_eq];exact value
    · have hp:x≠s5.getReg .x11+24#64:=fun he=>eq (he.trans address)
      rw [if_neg hp,MachineState.getMem_setMem_ne eq]
  have fr:RegsPreserved mods s s6:=by intro q hq;cases q <;> first | exact False.elim (hq (by decide)) | rfl
  have nextVal:s6.getReg .x10=word (bs 2-bs 1-1):=by
    simp only [s6,b2760,Result.toState_getReg,b2760Sym.res,E.eval,BinOp.eval,RegFile.get];rw [g4,(show s5.getReg .x16=s.getReg .x16 from rfl).trans prior,(show word (bs 1) ^^^ 18446744073709551615#64 = ~~~word (bs 1) from BitVec.xor_allOnes),gap _ _ incr]
  exact ⟨s6,(((((step0.trans step1).trans step2).trans step3).trans step4).trans step5),pc5,fr,⟨by rw [writeMem,MachineState.getMem_setMem_eq],fun x ne=>by rw [writeMem,MachineState.getMem_setMem_ne ne] <;>rfl⟩,nextVal,g4⟩
#print axioms write
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field1
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev mods : List Reg := [.x10,.x15,.x16]
theorem write (s:MachineState)(p:Nat)(r:Bool)(bs rem:Fin 4→Nat)(val:Nat)(pc:s.pc=0x2770#64)
    (h:Source s p r bs rem)(stack:s.getReg .x2=word p)(out:s.getReg .x11=0x1c1068#64)
    (tab:s.getReg .x13=word (tableAddr r))(dig:s.getReg .x10=word val)(small:val≤185)(prior:s.getReg .x14=word (bs 2))(incr:bs 2<bs 3) :
 ∃t,Steps verifyImage s 10 13 t ∧ t.pc=0x2798#64 ∧ RegsPreserved mods s t ∧
  FieldWrite s t 2 (rem 2+bucket r 2*val) ∧ t.getReg .x10=word (bs 3-bs 2-1) ∧ t.getReg .x15=word (bs 3):=by
  let s1:=b2770 s
  have p0:s.getReg .x13+signExtend12 8#12=word (tableAddr r+4*(2:Fin 4).val):=by rw [tab];exact (BitVec.ofNat_add ..).symm
  have step0:=b2770_steps s pc (by rw [p0];exact tableSlot r 2)
  have g0:s1.getReg .x15=word (bucket r 2):=by
    change ((s.getWord32 _).zeroExtend 64)=_
    rw [p0,(show s.getWord32 (word (tableAddr r+4*(2:Fin 4).val))=s.getWord32 (word (tableAddr r+4*(2:Fin 4).val)) from rfl),h.table 2]
    exact half _ (by have:=size_bucket r 2;omega)
  have pc0:s1.pc=0x2774#64:=by change s.pc+4#64=_;rw [pc];rfl
  let s2:=b2774 s1
  have step1:=b2774_steps s1 pc0 (by trivial)
  have g1:s2.getReg .x10=word val <<< 32:=by change s1.getReg .x10 <<< 32=_;rw [(show s1.getReg .x10=s.getReg .x10 from rfl).trans dig]
  have pc1:s2.pc=0x2778#64:=rfl
  let s3:=b2778 s2
  have p2:s2.getReg .x2+signExtend12 144#12=word (p+136+4*(2:Fin 4).val):=by rw [(show s2.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step2:=b2778_steps s2 pc1 (by rw [p2];exact areaSlot p h.upper h.align 144 (by decide) (by decide))
  have g2:s3.getReg .x16=word (rem 2):=by
    change ((s2.getWord32 _).zeroExtend 64)=_
    rw [p2,(show s2.getWord32 (word (p+136+4*(2:Fin 4).val))=s.getWord32 (word (p+136+4*(2:Fin 4).val)) from rfl),h.rems 2]
    exact half _ (by have:=h.limited 2;have:=size_bucket r 2;omega)
  have pc2:s3.pc=0x277c#64:=by change s2.pc+4#64=_;rw [pc1];rfl
  let s4:=b277c s3
  have step3:=b277c_steps s3 pc2 (by trivial)
  have g3:s4.getReg .x10=word (bucket r 2*val):=by
    change s3.getReg .x15*(s3.getReg .x10 >>>32)=_;rw [(show s3.getReg .x10=s2.getReg .x10 from rfl).trans g1,(show s3.getReg .x15=s1.getReg .x15 from rfl).trans g0,WireChoose.truncate_counter _ (by omega)];rw [wordMul]
  have pc3:s4.pc=0x2784#64:=rfl
  let s5:=b2784 s4
  have p4:s4.getReg .x2+signExtend12 132#12=word (p+120+4*(3:Fin 4).val):=by rw [(show s4.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step4:=b2784_steps s4 pc3 (by rw [p4];exact areaSlot p h.upper h.align 132 (by decide) (by decide))
  have g4:s5.getReg .x15=word (bs 3):=by
    change ((s4.getWord32 _).signExtend 64)=_
    rw [p4,(show s4.getWord32 (word (p+120+4*(3:Fin 4).val))=s.getWord32 (word (p+120+4*(3:Fin 4).val)) from rfl),h.bar 3]
    exact signedNat _ (by have:=h.small 3;omega)
  have pc4:s5.pc=0x2788#64:=by change s4.pc+4#64=_;rw [pc3];rfl
  let s6:=b2788 s5
  have step5:=b2788_steps s5 pc4 (by simp [Result.obligs,b2788Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(show s5.getReg .x11=s.getReg .x11 from rfl).trans out] <;> decide)
  have pc5:s6.pc=0x2798#64:=rfl
  have address:s5.getReg .x11+32#64=outAddr 2:=by rw [(show s5.getReg .x11=s.getReg .x11 from rfl).trans out];rfl
  have value:s5.getReg .x10+s5.getReg .x16=word (rem 2+bucket r 2*val):=by rw [(show s5.getReg .x10=s4.getReg .x10 from rfl).trans g3,(show s5.getReg .x16=s3.getReg .x16 from rfl).trans g2,wordAdd,Nat.add_comm]
  have writeMem (x:Word):s6.getMem x=(s5.setMem (outAddr 2) (word (rem 2+bucket r 2*val))).getMem x:=by
    simp only [s6,b2788,Result.toState_getMem,b2788Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get]
    change (if x=s5.getReg .x11+32#64 then s5.getReg .x10+s5.getReg .x16 else s5.getMem x)=_
    by_cases eq:x=outAddr 2
    · have hp:=eq.trans address.symm;rw [if_pos hp,eq,MachineState.getMem_setMem_eq];exact value
    · have hp:x≠s5.getReg .x11+32#64:=fun he=>eq (he.trans address)
      rw [if_neg hp,MachineState.getMem_setMem_ne eq]
  have fr:RegsPreserved mods s s6:=by intro q hq;cases q <;> first | exact False.elim (hq (by decide)) | rfl
  have nextVal:s6.getReg .x10=word (bs 3-bs 2-1):=by
    simp only [s6,b2788,Result.toState_getReg,b2788Sym.res,E.eval,BinOp.eval,RegFile.get];rw [g4,(show s5.getReg .x14=s.getReg .x14 from rfl).trans prior,(show word (bs 2) ^^^ 18446744073709551615#64 = ~~~word (bs 2) from BitVec.xor_allOnes),gap _ _ incr]
  exact ⟨s6,(((((step0.trans step1).trans step2).trans step3).trans step4).trans step5),pc5,fr,⟨by rw [writeMem,MachineState.getMem_setMem_eq],fun x ne=>by rw [writeMem,MachineState.getMem_setMem_ne ne] <;>rfl⟩,nextVal,g4⟩
#print axioms write
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field2
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev mods : List Reg := [.x10,.x13,.x14]
theorem write (s:MachineState)(p:Nat)(r:Bool)(bs rem:Fin 4→Nat)(val:Nat)(pc:s.pc=0x2798#64)
    (h:Source s p r bs rem)(stack:s.getReg .x2=word p)(out:s.getReg .x11=0x1c1068#64)
    (tab:s.getReg .x13=word (tableAddr r))(dig:s.getReg .x10=word val)(small:val≤185) :
 ∃t,Steps verifyImage s 7 10 t ∧ t.pc=0x27b4#64 ∧ RegsPreserved mods s t ∧
  FieldWrite s t 3 (rem 3+bucket r 3*val):=by
  let s1:=b2798 s
  have p0:s.getReg .x13+signExtend12 12#12=word (tableAddr r+4*(3:Fin 4).val):=by rw [tab];exact (BitVec.ofNat_add ..).symm
  have step0:=b2798_steps s pc (by rw [p0];exact tableSlot r 3)
  have g0:s1.getReg .x13=word (bucket r 3):=by
    change ((s.getWord32 _).zeroExtend 64)=_
    rw [p0,(show s.getWord32 (word (tableAddr r+4*(3:Fin 4).val))=s.getWord32 (word (tableAddr r+4*(3:Fin 4).val)) from rfl),h.table 3]
    exact half _ (by have:=size_bucket r 3;omega)
  have pc0:s1.pc=0x279c#64:=by change s.pc+4#64=_;rw [pc];rfl
  let s2:=b279c s1
  have p1:s1.getReg .x2+signExtend12 148#12=word (p+136+4*(3:Fin 4).val):=by rw [(show s1.getReg .x2=s.getReg .x2 from rfl).trans stack];exact (BitVec.ofNat_add ..).symm
  have step1:=b279c_steps s1 pc0 (by rw [p1];exact areaSlot p h.upper h.align 148 (by decide) (by decide))
  have g1:s2.getReg .x14=word (rem 3):=by
    change ((s1.getWord32 _).zeroExtend 64)=_
    rw [p1,(show s1.getWord32 (word (p+136+4*(3:Fin 4).val))=s.getWord32 (word (p+136+4*(3:Fin 4).val)) from rfl),h.rems 3]
    exact half _ (by have:=h.limited 3;have:=size_bucket r 3;omega)
  have pc1:s2.pc=0x27a0#64:=by change s1.pc+4#64=_;rw [pc0];rfl
  let s3:=b27a0 s2
  have step2:=b27a0_steps s2 pc1 (by simp [Result.obligs,b27a0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(show s2.getReg .x11=s.getReg .x11 from rfl).trans out] <;> decide)
  have pc2:s3.pc=0x27b4#64:=rfl
  have address:s2.getReg .x11+40#64=outAddr 3:=by rw [(show s2.getReg .x11=s.getReg .x11 from rfl).trans out];rfl
  have value:s2.getReg .x13*((s2.getReg .x10 <<< 32) >>>32)+s2.getReg .x14=word (rem 3+bucket r 3*val):=by rw [(show s2.getReg .x13=s1.getReg .x13 from rfl).trans g0,(show s2.getReg .x10=s.getReg .x10 from rfl).trans dig,g1,WireChoose.truncate_counter _ (by omega),wordMul,wordAdd,Nat.add_comm]
  have writeMem (x:Word):s3.getMem x=(s2.setMem (outAddr 3) (word (rem 3+bucket r 3*val))).getMem x:=by
    simp only [s3,b27a0,Result.toState_getMem,b27a0Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get]
    change (if x=s2.getReg .x11+40#64 then s2.getReg .x13*((s2.getReg .x10 <<< 32) >>>32)+s2.getReg .x14 else s2.getMem x)=_
    by_cases eq:x=outAddr 3
    · have hp:=eq.trans address.symm;rw [if_pos hp,eq,MachineState.getMem_setMem_eq];exact value
    · have hp:x≠s2.getReg .x11+40#64:=fun he=>eq (he.trans address)
      rw [if_neg hp,MachineState.getMem_setMem_ne eq]
  have fr:RegsPreserved mods s s3:=by intro q hq;cases q <;> first | exact False.elim (hq (by decide)) | rfl
  exact ⟨s3,((step0.trans step1).trans step2),pc2,fr,⟨by rw [writeMem,MachineState.getMem_setMem_eq],fun x ne=>by rw [writeMem,MachineState.getMem_setMem_ne ne] <;>rfl⟩⟩
#print axioms write
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex.Field3
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev dynamic : List Reg := [.x5,.x7,.x10,.x28,.x29,.x30,.x31]
structure Control (s:MachineState)(k v:Nat) : Prop where
  amount:s.getReg .x6=word k
  residue:s.getReg .x12=word v
  negative:s.getReg .x14= -word k
  scale:s.getReg .x15=1#64
structure Bounds (s:MachineState)(k v lo hi:Nat) extends Control s k v where
  left:s.getReg .x5=word lo
  right:s.getReg .x7=word hi

theorem Control.keep {s t:MachineState}{k v:Nat} (h:Control s k v)(f:RegsPreserved dynamic s t):Control t k v:=
 ⟨(f .x6 (by decide)).trans h.amount,(f .x12 (by decide)).trans h.residue,(f .x14 (by decide)).trans h.negative,(f .x15 (by decide)).trans h.scale⟩

theorem frameTrans {s t u:MachineState}(a:RegsPreserved dynamic s t)(b:RegsPreserved dynamic t u):RegsPreserved dynamic s u:=fun r h=>(b r h).trans (a r h)

abbrev mid (lo hi:Nat) := (lo+hi+1)/2

structure Probe (s:MachineState)(k v lo hi:Nat) extends Bounds s k v lo hi where
  candidate:s.getReg .x10=word (mid lo hi)
  choose:s.getReg .x28=word ((mid lo hi).choose k)

theorem probe (s:MachineState)(k v lo hi:Nat)(hk:0<k)(cap:k≤4)(lower:k-1≤lo)(span:lo<hi)(bound:hi≤185)
 (pc:s.pc=0x2674#64)(b:Bounds s k v lo hi) :
 ∃t,Steps verifyImage s (7+8*k) (7+14*k) t ∧ t.pc=0x26b8#64 ∧ Probe t k v lo hi ∧
   RegsPreserved dynamic s t ∧ ∀ x,t.getMem x=s.getMem x:=by
  let a:=b2674 s
  have regs:RegsPreserved [.x10] s a:=SymState.regsPreserved (by decide) s _
  have midA:a.getReg .x10=word (mid lo hi):=by
    change BinOp.eval (.w .srl) (s.getReg .x7+s.getReg .x5+1#64) 1#64=_
    rw [b.right,b.left];exact midpoint lo hi (by omega) bound
  have enough:k≤mid lo hi:=by dsimp [mid];omega
  have aPC:a.pc=0x268c#64:=by
    change (if !BitVec.ult (BinOp.eval (.w .srl) (s.getReg .x7+s.getReg .x5+1#64) 1#64) (s.getReg .x6) then 0x268c#64 else 0x2684#64)=_
    rw [b.amount,b.right,b.left,midpoint lo hi (by omega) bound,wordLE k (mid lo hi) (by omega) (by dsimp [mid];omega),decide_eq_true enough];rfl
  obtain ⟨t,run,endPc,wordRes,saved,mem⟩:=WireChoose.calculate .probe (mid lo hi) k (by dsimp [mid];omega) cap hk enough a aPC midA
    ((regs .x14 (by decide)).trans b.negative) ((regs .x15 (by decide)).trans b.scale)
  have f:RegsPreserved dynamic s t:=fun r h=>
    (saved r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ WireChoose.Lane.probe.modified) r h)).trans
    (regs r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x10]) r h))
  have prefixRun:=b2674_steps s pc (by trivial)
  exact ⟨t,by simpa only [show 4+(3+8*k)=7+8*k by omega,show 4+(3+14*k)=7+14*k by omega] using prefixRun.trans run,endPc,⟨⟨b.toControl.keep f,(saved .x5 (by decide)).trans ((regs .x5 (by decide)).trans b.left),
    (saved .x7 (by decide)).trans ((regs .x7 (by decide)).trans b.right)⟩,(saved .x10 (by decide)).trans midA,wordRes⟩,f,mem⟩
#print axioms probe
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev lower (k v lo hi:Nat) := if (mid lo hi).choose k≤v then mid lo hi else lo
abbrev upper (k v lo hi:Nat) := if (mid lo hi).choose k≤v then hi else mid lo hi-1

theorem compareProbe (s:MachineState)(k v lo hi:Nat)(cap:k≤4)(span:lo<hi)(bound:hi≤185)(fits:v<2^31)
 (pc:s.pc=0x26b8#64)(b:Probe s k v lo hi) :
 ∃t c,Steps verifyImage s c c t ∧ c≤5 ∧ t.pc=0x266c#64 ∧ Bounds t k v (lower k v lo hi) (upper k v lo hi) ∧
   RegsPreserved dynamic s t ∧ ∀ x,t.getMem x=s.getMem x:=by
  let m:=mid lo hi
  let val:=m.choose k
  have hm:m≤185:=by dsimp [m,mid];omega
  have sz:val<2^31:=smallChoose m k hm cap
  let a:=b26b8 s
  have run:=b26b8_steps s pc (by trivial)
  have f:RegsPreserved [.x28] s a:=SymState.regsPreserved (by decide) s _
  have x28:a.getReg .x28=word val:=by
    change BinOp.eval (.w .add) (s.getReg .x28) 0#64=_
    rw [b.choose];exact signedW _ sz
  have go:a.pc=if v<val then 0x26cc#64 else 0x26c0#64:=by
    change (if BitVec.ult (s.getReg .x12) (BinOp.eval (.w .add) (s.getReg .x28) 0#64) then _ else _)=_
    rw [b.residue,b.choose,signedW _ sz,wordLT _ _ (by omega) (by omega)]
    by_cases h:v<val <;> simp [h,E.eval]
  by_cases ok:val≤v
  · have step:=b26c0_steps a (by rw [go,if_neg (by omega : ¬v<val)]) (by trivial)
    let t:=b26c0 a
    have g:RegsPreserved [.x5] a t:=SymState.regsPreserved (by decide) a _
    have keep:RegsPreserved dynamic s t:=fun r h=>(g r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x5]) r h)).trans
      (f r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x28]) r h))
    have endPc:t.pc=0x266c#64:=by
      change (if !BitVec.ult (a.getReg .x12) (a.getReg .x28) then _ else _)=_
      rw [(f .x12 (by decide)).trans b.residue,x28,wordLE _ _ (by omega) (by omega),decide_eq_true ok];rfl
    have left:t.getReg .x5=word m:=(f .x10 (by decide)).trans b.candidate
    refine ⟨t,4,run.trans step,by decide,endPc,⟨b.toControl.keep keep,?_,?_⟩,keep,fun _=>rfl⟩
    · change (mid lo hi).choose k≤v at ok;simpa only [lower,if_pos ok] using left
    · change (mid lo hi).choose k≤v at ok;simpa only [upper,if_pos ok] using (g .x7 (by decide)).trans ((f .x7 (by decide)).trans b.right)
  · have branch:=b26cc_steps a (by rw [go,if_pos (by omega : v<val)]) (by trivial)
    let u:=b26cc a
    have eq:u.pc=0x26d0#64:=by
      change (if !BitVec.ult (a.getReg .x12) (a.getReg .x28) then _ else _)=_
      rw [(f .x12 (by decide)).trans b.residue,x28,wordLE _ _ (by omega) (by omega),decide_eq_false ok];rfl
    let t:=b26d0 u
    have step:=b26d0_steps u eq (by trivial)
    have g:RegsPreserved [.x7] u t:=SymState.regsPreserved (by decide) u _
    have fromU:∀r,u.getReg r=a.getReg r:=fun r=>SymState.regsPreserved (st:=b26ccSym.res.st) (clob:=[]) (by decide) a _ r (by simp)
    have keep:RegsPreserved dynamic s t:=fun r h=>(g r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x7]) r h)).trans
      ((fromU r).trans (f r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x28]) r h)))
    have right:t.getReg .x7=word (m-1):=by
      change BinOp.eval (.w .add) (u.getReg .x10) 0xffffffffffffffff#64=_
      rw [fromU,(f .x10 (by decide)).trans b.candidate];exact subOne _ hm (by dsimp [m,mid];omega)
    refine ⟨t,5,(run.trans branch).trans step,by decide,rfl,⟨b.toControl.keep keep,?_,?_⟩,keep,fun _=>rfl⟩
    · change ¬(mid lo hi).choose k≤v at ok;simpa only [lower,if_neg ok] using (g .x5 (by decide)).trans ((fromU _).trans ((f .x5 (by decide)).trans b.left))
    · change ¬(mid lo hi).choose k≤v at ok;simpa only [upper,if_neg ok] using right

theorem checkBounds (s:MachineState)(k v lo hi:Nat)(bound:hi≤185)(order:lo≤hi)
 (pc:s.pc=0x266c#64)(b:Bounds s k v lo hi) :
 let t:=b266c s
 Steps verifyImage s 2 2 t ∧ t.pc=(if lo<hi then 0x2674#64 else 0x26d8#64) ∧ Bounds t k v lo hi ∧
 RegsPreserved dynamic s t ∧ ∀ x,t.getMem x=s.getMem x:=by
  let t:=b266c s
  have f:RegsPreserved [.x10] s t:=SymState.regsPreserved (by decide) s _
  have fr:RegsPreserved dynamic s t:=fun r h=>f r ((by intro r;cases r <;> decide : ∀r, r ∉ dynamic → r ∉ [.x10]) r h)
  refine ⟨b266c_steps s pc (by trivial),?_,⟨b.toControl.keep fr,(f .x5 (by decide)).trans b.left,(f .x7 (by decide)).trans b.right⟩,fr,fun _=>rfl⟩
  change (if !BitVec.ult (BinOp.eval (.w .add) (s.getReg .x5) 0#64) (s.getReg .x7) then _ else _)=_
  rw [b.left,b.right,signedW _ (by omega),wordLE _ _ (by omega) (by omega)]
  by_cases h:lo<hi
  · simp [h,show ¬hi≤lo by omega,E.eval]
  · simp [h,show hi≤lo by omega,E.eval]
#print axioms compareProbe
#print axioms checkBounds
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev kept : List Reg := [.x2,.x3,.x4,.x11,.x13]
def saved (s t:MachineState) : Prop:=∀r,r∈kept→t.getReg r=s.getReg r
def scratch (p:Nat) : List (Nat×Nat):=[(p+120,p+136)]

theorem signedGuard (n:Nat)(small:n<2^32) :
    BitVec.ult 48277229#64 ((BitVec.ofNat 32 n).signExtend 64)=decide (simplexRadix≤n):=by
  change decide (48277229<((BitVec.ofNat 32 n).signExtend 64).toNat)=decide (48277230≤n)
  have size:(BitVec.ofNat 32 n).toNat=n:=Nat.mod_eq_of_lt small
  by_cases low:n<2^31
  · rw [signedNat n low,show (word n).toNat=n from Nat.mod_eq_of_lt (by omega)]
    by_cases ok:48277230≤n
    · rw [decide_eq_true ok,decide_eq_true (by omega : 48277229<n)]
    · rw [decide_eq_false ok,decide_eq_false (by omega : ¬48277229<n)]
  · have sign:(BitVec.ofNat 32 n).msb=true:=by rw [BitVec.msb_eq_decide,size];exact decide_eq_true (by omega)
    simp only [BitVec.toNat_signExtend,sign,if_true,size,BitVec.toNat_setWidth]
    have gt:48277230≤n:=by omega
    rw [decide_eq_true gt];apply decide_eq_true;omega

theorem setUp (p rank:Nat)(r:Bool)(rem:Fin 4→Nat)(s:MachineState)(h:Input p rank r rem s) :
 ∃t c,Steps verifyImage s c c t ∧ c≤10 ∧ saved s t ∧ (∀x,t.getMem x=s.getMem x) ∧
 (if rank<simplexRadix then t.pc=0x2650#64 ∧ Control t 4 rank ∧ t.getReg .x7=word 185 ∧ t.getReg .x16=word (p+120)
  else t.pc=0x228c#64):=by
  let a:=b2610 s
  let u:=b2614 a
  have addr:s.getReg .x2+signExtend12 40#12=word (p+40):=by rw [h.stack];exact (BitVec.ofNat_add ..).symm
  have valid:accessValid (word (p+40)) 4=true:=by
    have low:=h.lower;have big:=h.upper;have mod:=h.align;simp [accessValid,rangeValid,MEMORY_BYTES,word];omega
  have first:=b2610_steps s h.pc (by rw [addr];exact valid)
  have pcA:a.pc=0x2614#64:=by change s.pc+4=_;rw [h.pc];rfl
  have second:=b2614_steps a pcA (by trivial)
  have rankA:a.getReg .x12=(BitVec.ofNat 32 rank).signExtend 64:=by change (s.getWord32 _).signExtend 64=_;rw [addr,h.rank]
  have pcU:u.pc=(if rank<simplexRadix then 0x2620#64 else 0x228c#64):=by
    change (if BitVec.ult 48277229#64 (a.getReg .x12) then _ else _)=_
    rw [rankA,signedGuard _ h.small];by_cases ok:rank<simplexRadix
    · simp [ok,show ¬simplexRadix≤rank by omega,E.eval]
    · simp [ok,show simplexRadix≤rank by omega,E.eval]
  have unchanged:saved s u:=by
    intro r hr;simp only [kept,List.mem_cons,List.mem_nil_iff,or_false] at hr;rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl
  by_cases ok:rank<simplexRadix
  · let t:=b2620 u
    have step:=b2620_steps u (by simpa only [if_pos ok] using pcU) (by trivial)
    have fr:RegsPreserved [.x6,.x7,.x14,.x15,.x16] u t:=SymState.regsPreserved (by decide) u _
    have value:u.getReg .x12=word rank:=rankA.trans (signedNat _ (by change rank<48277230 at ok;omega))
    refine ⟨t,10,(first.trans second).trans step,by decide,fun q hq=>(fr q ((by intro j;cases j <;> decide :
      ∀j,j∈kept→¬j∈[.x6,.x7,.x14,.x15,.x16]) q hq)).trans (unchanged q hq),fun _=>rfl,?_⟩
    rw [if_pos ok];refine ⟨rfl,⟨rfl,(fr .x12 (by decide)).trans value,rfl,rfl⟩,rfl,?_⟩
    change u.getReg .x2+120#64=_;rw [unchanged .x2 (by decide),h.stack];exact (BitVec.ofNat_add ..).symm
  · exact ⟨u,4,first.trans second,by decide,unchanged,fun _=>rfl,by simpa only [if_neg ok] using pcU⟩
#print axioms setUp
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem search (k v fuel lo hi:Nat)(hk:0<k)(cap:k≤4)(lower0:k-1≤lo)(order:lo≤hi)(bound:hi≤185)
 (fits:v<2^31)(width:hi-lo<2^fuel)(s:MachineState)
 (pc:s.pc=(if lo<hi then 0x2674#64 else 0x26d8#64))(b:Bounds s k v lo hi) :
 ∃t n c,Steps verifyImage s n c t ∧ c≤(14+14*k)*fuel ∧ t.pc=0x26d8#64 ∧ Control t k v ∧
   t.getReg .x5=word (Simplex.boundary k v fuel lo hi) ∧ RegsPreserved dynamic s t ∧ ∀ x,t.getMem x=s.getMem x:=by
  induction fuel generalizing lo hi s with
  | zero=>
    have no:¬lo<hi:=by norm_num at width;omega
    exact ⟨s,0,0,.refl s,by omega,by simpa only [if_neg no] using pc,b.toControl,b.left,RegsPreserved.refl dynamic s,fun _=>rfl⟩
  | succ fuel ih=>
    by_cases active:lo<hi
    · obtain ⟨a,probeRun,atProbe,result,keep1,mem1⟩:=probe s k v lo hi hk cap lower0 active bound (by simpa only [if_pos active] using pc) b
      obtain ⟨u,nc,cmp,capC,atCheck,updated,keep2,mem2⟩:=compareProbe a k v lo hi cap active bound fits atProbe result
      let l:=lower k v lo hi
      let h:=upper k v lo hi
      have valid:lo≤l ∧ l≤h ∧ h≤hi ∧ h-l<2^fuel:=by
        dsimp only [l,h,lower,upper,mid];rw [pow_succ] at width
        split <;> omega
      obtain ⟨gate,head,data,keep3,mem3⟩:=checkBounds u k v l h (by omega) valid.2.1 atCheck updated
      obtain ⟨t,m,c,rest,limit,exit,ctrl,chosen,keep4,mem4⟩:=ih l h (by omega) valid.2.1 (by omega) valid.2.2.2 _ head data
      have term:Simplex.boundary k v (fuel+1) lo hi=Simplex.boundary k v fuel l h:=by
        rw [Simplex.boundary,if_pos active];dsimp only [l,h,lower,upper,mid];split <;> rfl
      refine ⟨t,_,_,((probeRun.trans cmp).trans gate).trans rest,?_,exit,ctrl,by rw [term];exact chosen,
        frameTrans (frameTrans (frameTrans keep1 keep2) keep3) keep4,fun x=>(mem4 x).trans ((mem3 x).trans ((mem2 x).trans (mem1 x)))⟩
      rw [Nat.mul_succ];omega
    · rw [if_neg active] at pc
      refine ⟨s,0,0,.refl s,Nat.zero_le _,pc,b.toControl,?_,RegsPreserved.refl dynamic s,fun _=>rfl⟩
      rw [Simplex.boundary,if_neg active];exact b.left

theorem select (k v lim:Nat)(hk:0<k)(cap:k≤4)(room:k≤lim)(bound:lim≤186)(fits:v<2^31)
 (s:MachineState)(pc:s.pc=0x2650#64)(ctl:Control s k v)(endBar:s.getReg .x7=word (lim-1)) :
 ∃t n c,Steps verifyImage s n c t ∧ c≤7+(14+14*k)*8 ∧ t.pc=0x26d8#64 ∧ Control t k v ∧
 t.getReg .x5=word (Simplex.lowerBound k v lim) ∧ t.getReg .x17=word (k-1) ∧
 RegsPreserved (.x17::dynamic) s t ∧ ∀x,t.getMem x=s.getMem x:=by
  let a:=b2650 s
  have regA:RegsPreserved [.x5,.x10,.x17] s a:=SymState.regsPreserved (by decide) s _
  have counter:a.getReg .x17=word (k-1):=by change s.getReg .x6+0xffffffffffffffff#64=_;rw [ctl.amount,smaller k hk]
  have low:a.getReg .x5=word (k-1):=counter
  have expect:a.pc=(if k-1<lim-1 then 0x2664#64 else 0x26d8#64):=by
    change (if !BitVec.ult (s.getReg .x6+0xffffffffffffffff#64) ((s.getReg .x7 <<< 32) >>>32) then _ else _)=_
    rw [ctl.amount,smaller k hk,endBar,WireChoose.truncate_counter _ (by omega),wordLE _ _ (by omega) (by omega)]
    by_cases h:k-1<lim-1 <;> simp [h,show (lim-1≤k-1)↔¬k-1<lim-1 by omega,E.eval]
  have ready:∃u n,Steps verifyImage s n n u ∧ n≤7 ∧ u.pc=(if k-1<lim-1 then 0x2674#64 else 0x26d8#64) ∧
    Bounds u k v (k-1) (lim-1) ∧ u.getReg .x17=word (k-1) ∧ RegsPreserved [.x5,.x10,.x17] s u ∧ ∀x,u.getMem x=s.getMem x:=by
    have beginRun:=b2650_steps s pc (by trivial)
    have ca:Control a k v:=⟨(regA .x6 (by decide)).trans ctl.amount,(regA .x12 (by decide)).trans ctl.residue,
      (regA .x14 (by decide)).trans ctl.negative,(regA .x15 (by decide)).trans ctl.scale⟩
    by_cases act:k-1<lim-1
    · have step:=b2664_steps a (by simpa only [if_pos act] using expect) (by trivial)
      let u:=b2664 a
      have f:RegsPreserved [.x5] a u:=SymState.regsPreserved (by decide) a _
      have cf:Control u k v:=⟨(f .x6 (by decide)).trans ca.amount,(f .x12 (by decide)).trans ca.residue,
        (f .x14 (by decide)).trans ca.negative,(f .x15 (by decide)).trans ca.scale⟩
      refine ⟨u,7,beginRun.trans step,by decide,by rw [if_pos act];rfl,
        ⟨cf,counter,(f .x7 (by decide)).trans ((regA .x7 (by decide)).trans endBar)⟩,(f .x17 (by decide)).trans counter,
        fun r h=>(f r ((by intro r;cases r <;> decide : ∀r, r ∉ [.x5,.x10,.x17] → r ∉ [.x5]) r h)).trans (regA r h),fun _=>rfl⟩
    · refine ⟨a,5,beginRun,by decide,by simpa only [if_neg act] using expect,⟨ca,low,(regA .x7 (by decide)).trans endBar⟩,counter,regA,fun _=>rfl⟩
  obtain ⟨u,n,boot,boundCost,up,uc,idx,safe,mem⟩:=ready
  obtain ⟨t,m,c,run,price,ip,cc,b,keep,kept⟩:=search k v 8 (k-1) (lim-1) hk cap le_rfl (by omega) (by omega) fits (by omega) u up uc
  refine ⟨t,_,_,boot.trans run,by omega,ip,cc,b,(keep .x17 (by decide)).trans idx,?_,fun x=>(kept x).trans (mem x)⟩
  intro r h
  exact (keep r ((by intro r;cases r <;> decide : ∀r, r ∉ (.x17::dynamic) → r ∉ dynamic) r h)).trans
    (safe r ((by intro r;cases r <;> decide : ∀r, r ∉ (.x17::dynamic) → r ∉ [.x5,.x10,.x17]) r h))
#print axioms search
#print axioms select
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev exitMods : List Reg := [.x6,.x7,.x10,.x12,.x14,.x28]
abbrev binMods : List Reg := [.x6,.x7,.x10,.x28]
theorem computeResidual (s:MachineState)(k b v:Nat)(positive:0<k)(cap:k≤4)(small:b≤185)
 (pc:s.pc=(if b<k then 0x2638#64 else 0x26f0#64))(ctl:Control s k v)(bar:s.getReg .x5=word b) :
 ∃t n c,Steps verifyImage s n c t ∧ c≤4+14*k ∧ t.pc=0x263c#64 ∧ t.getReg .x10=word (b.choose k) ∧
   RegsPreserved binMods s t ∧ ∀ x,t.getMem x=s.getMem x:=by
  by_cases none:b<k
  · have do0:=b2638_steps s (by simpa only [if_pos none] using pc) (by trivial)
    refine ⟨_,1,1,do0,by omega,rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
    rw [Nat.choose_eq_zero_of_lt none];rfl
  · obtain ⟨t,run,toJump,value,fr,mem⟩:=WireChoose.calculate .residual b k (by omega) cap positive (by omega) s
      (by change s.pc=0x26f0#64;simpa only [if_neg none] using pc) bar ctl.negative ctl.scale
    have j:=b271c_steps t toJump (by trivial)
    have f:RegsPreserved [] t (b271c t):=SymState.regsPreserved (by decide) t _
    refine ⟨_,_,_,run.trans j,by omega,rfl,(f .x10 (by decide)).trans value,
      fun r h=>(f r (by simp)).trans (fr r ((by intro r;cases r <;> decide :
      ∀r, r ∉ binMods → r ∉ WireChoose.Lane.residual.modified) r h)),fun x=>mem x⟩

theorem residual (s:MachineState)(k b v:Nat)(positive:0<k)(cap:k≤4)(small:b≤185)(fits:v<2^31)(affordable:b.choose k≤v)
 (pc:s.pc=(if b<k then 0x2638#64 else 0x26f0#64))(ctl:Control s k v)(bar:s.getReg .x5=word b)(idx:s.getReg .x17=word (k-1)) :
 ∃t n c,Steps verifyImage s n c t ∧ c≤9+14*k ∧ t.pc=(if k=1 then 0x2720#64 else 0x2650#64) ∧
 Control t (k-1) (v-b.choose k) ∧ (0<b→t.getReg .x7=word (b-1)) ∧ RegsPreserved exitMods s t ∧ ∀x,t.getMem x=s.getMem x:=by
  obtain ⟨t,n,c,chooseRun,fee,toFinish,value,fr,mem⟩:=computeResidual s k b v positive cap small pc ctl bar
  let u:=b263c t
  have done:=b263c_steps t toFinish (by trivial)
  have f:RegsPreserved [.x6,.x7,.x12,.x14] t u:=SymState.regsPreserved (by decide) t _
  have x17:t.getReg .x17=word (k-1):=(fr .x17 (by decide)).trans idx
  have hminus: -word k+1#64= -word (k-1):=by cases k with
    | zero=>omega
    | succ k=>simp [word,BitVec.ofNat_add];bv_omega
  have keep:RegsPreserved exitMods s u:=fun r h=>(f r ((by intro r;cases r <;> decide :
    ∀r,r ∉ exitMods → r ∉ [.x6,.x7,.x12,.x14]) r h)).trans (fr r ((by intro r;cases r <;> decide : ∀r,r ∉ exitMods → r ∉ binMods) r h))
  refine ⟨u,_,_,chooseRun.trans done,by omega,?_,⟨x17,?_,?_,(keep .x15 (by decide)).trans ctl.scale⟩,?_,keep,fun x=>mem x⟩
  · change (if t.getReg .x17==0#64 then _ else _)=_
    rw [x17];interval_cases k <;> rfl
  · change BinOp.eval (.w .sub) (t.getReg .x12) (t.getReg .x10)=_
    rw [(fr .x12 (by decide)).trans ctl.residue,value,subValue _ _ fits affordable]
  · change t.getReg .x14+1#64=_;rw [(fr .x14 (by decide)).trans ctl.negative,hminus]
  · intro nonzero;change BinOp.eval (.w .add) (t.getReg .x5) 0xffffffffffffffff#64=_
    rw [(fr .x5 (by decide)).trans bar,subOne b small nonzero]
#print axioms residual
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev barAddr (p j:Nat):Word:=word (p+120+4*j)

structure BarsWrite (s t:MachineState)(p j b:Nat):Prop where
  value:t.getWord32 (barAddr p j)=.ofNat 32 b
  other:∀ i, i<4→i≠j→t.getWord32 (barAddr p i)=s.getWord32 (barAddr p i)
  outside:MemEqOutside (scratch p) s t

theorem storeBar (s:MachineState)(p k b v:Nat)(okp:p%8=0)(room:p≤0xe00000)(positive:0<k)(cap:k≤4)(small:b≤185)
 (pc:s.pc=0x26d8#64)(ctl:Control s k v)(bar:s.getReg .x5=word b)(idx:s.getReg .x17=word (k-1))(base:s.getReg .x16=word (p+120)) :
 ∃t,Steps verifyImage s 6 6 t ∧ t.pc=(if b<k then 0x2638#64 else 0x26f0#64) ∧ Control t k v ∧
  RegsPreserved [.x7,.x10] s t ∧ BarsWrite s t p (k-1) b:=by
  let a:=b26d8 s
  let u:=b26e8 a
  let t:=b26ec u
  let j:=k-1
  have ran:=b26d8_steps s pc (by trivial)
  have f:RegsPreserved [.x7,.x10] s a:=SymState.regsPreserved (by decide) s _
  have addr:a.getReg .x10=barAddr p j:=by
    change s.getReg .x16+(s.getReg .x17 <<< 2)=_;rw [base,idx]
    have shift:word (k-1) <<< 2=word (4*(k-1)):=by interval_cases k <;> decide
    rw [shift,←BitVec.ofNat_add]
  have low: u.getReg .x7=word b:=by
    change ((s.getReg .x5 <<< 32) >>>32)=_;rw [bar,WireChoose.truncate_counter _ (by omega)]
  have valid:accessValid (a.getReg .x10+signExtend12 0#12) 4=true:=by
    change accessValid (a.getReg .x10+0#64) 4=true;rw [BitVec.add_zero,addr];simp [barAddr,word,accessValid,rangeValid,MEMORY_BYTES,j];omega
  have put:=b26e8_steps a rfl valid
  have up:u.pc=0x26ec#64:=rfl
  have branch:=b26ec_steps u up (by trivial)
  have uframe:∀r,u.getReg r=a.getReg r:=fun _=>rfl
  have tframe:RegsPreserved [] u t:=SymState.regsPreserved (by decide) u _
  have fr:RegsPreserved [.x7,.x10] s t:=fun r h=>(tframe r (by simp)).trans ((uframe r).trans (f r h))
  have side (x:Word):t.getMem x=(s.setWord32 (barAddr p j) (.ofNat 32 b)).getMem x:=by
    change (a.setWord32 (a.getReg .x10+0#64) ((a.getReg .x5).truncate 32)).getMem x=_
    rw [BitVec.add_zero,addr,(f .x5 (by decide)).trans bar,trunc _ (by omega)]
    rfl
  have words (x:Word):t.getWord32 x=(s.setWord32 (barAddr p j) (.ofNat 32 b)).getWord32 x:=by unfold MachineState.getWord32;rw [side]
  have sizes (i:Nat)(si:i<4): (barAddr p i).toNat=p+120+4*i:=Nat.mod_eq_of_lt (by omega)
  have sj:j<4:=by dsimp [j];omega
  have addressOk (i:Nat)(si:i<4):(barAddr p i).toNat%4=0:=by rw [sizes i si];omega
  refine ⟨t,(ran.trans put).trans branch,?_,⟨(fr .x6 (by decide)).trans ctl.amount,(fr .x12 (by decide)).trans ctl.residue,
    (fr .x14 (by decide)).trans ctl.negative,(fr .x15 (by decide)).trans ctl.scale⟩,fr,⟨?_,?_,?_⟩⟩
  · change (if BitVec.ult (u.getReg .x7) (u.getReg .x6) then _ else _)=_
    rw [low,(uframe .x6).trans ((f .x6 (by decide)).trans ctl.amount),wordLT _ _ (by omega) (by omega)]
    by_cases q:b<k <;> simp [q,E.eval]
  · rw [words];exact PacketMemory.getWord32_setWord32_eq .. 
  · intro i si diff;rw [words];apply PacketMemory.getWord32_setWord32_ne _ _ _ _ (addressOk j sj) (addressOk i si)
    intro eq;have e:=congrArg BitVec.toNat eq;rw [sizes i si,sizes j sj] at e;omega
  · intro x ex;rw [side];apply PacketMemory.getMem_setWord32_ne
    have away:=ex (p+120,p+136) (by simp [scratch])
    intro eq;rw [eq] at away
    have a:=sizes j sj
    have all:=alignToDword_add_byteOffset (barAddr p j)
    have byte:=byteOffset_eq (barAddr p j)
    omega
#print axioms storeBar
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
open WireDecodeQuotaProof.Block
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev barMods : List Reg := [.x5,.x6,.x7,.x10,.x12,.x14,.x17,.x28,.x29,.x30,.x31]

theorem selected (k lim v:Nat)(upper0:lim≤186)(space:v<lim.choose (k+1)) :
 let b:=Simplex.lowerBound (k+1) v lim
 k≤b ∧ b<lim ∧ b.choose (k+1)≤v ∧ v-b.choose (k+1)<b.choose k:=by
  let b:=Simplex.lowerBound (k+1) v lim
  let vs:=Simplex.unrank k b (v-b.choose (k+1))
  obtain ⟨len,leg,rank⟩:=Simplex.unrank_correct (k+1) lim v upper0 space
  change vs.length+1=k+1 at len
  change b<lim ∧ Simplex.legal b vs at leg
  change b.choose (vs.length+1)+Simplex.rank vs=v at rank
  have length:vs.length=k:=by omega
  rw [length] at rank
  have h:=Simplex.enough_slots leg.2;have cap:=Simplex.rank_bounded leg.2
  rw [length] at cap
  change k≤b ∧ b<lim ∧ b.choose (k+1)≤v ∧ v-b.choose (k+1)<b.choose k
  exact ⟨by omega,leg.1,by omega,by omega⟩

theorem readFrame {s t:MachineState}(mem:∀x,t.getMem x=s.getMem x)(x:Word) : t.getWord32 x=s.getWord32 x:=by unfold MachineState.getWord32;rw [mem]

theorem digit (k lim v p:Nat)(cap:k+1≤4)(room:k+1≤lim)(upper0:lim≤186)(space:v<lim.choose (k+1))(fits:v<2^31)
 (align:p%8=0)(bound:p≤0xe00000)(s:MachineState)(pc:s.pc=0x2650#64)
 (ctl:Control s (k+1) v)(endBar:s.getReg .x7=word (lim-1))(base:s.getReg .x16=word (p+120)) :
 let b:=Simplex.lowerBound (k+1) v lim
 ∃t n c,Steps verifyImage s n c t ∧ c≤134+126*(k+1) ∧ t.pc=(if k=0 then 0x2720#64 else 0x2650#64) ∧
  Control t k (v-b.choose (k+1)) ∧ (0<b→t.getReg .x7=word (b-1)) ∧ RegsPreserved barMods s t ∧ BarsWrite s t p k b:=by
  let b:=Simplex.lowerBound (k+1) v lim
  obtain ⟨lo,hi,price,rest⟩:=selected k lim v upper0 space
  have small:b≤185:=by change b<lim at hi;omega
  obtain ⟨a,n,c,start,limit,aPc,aCtrl,best,idx,fa,ma⟩:=select (k+1) v lim (by omega) cap room upper0 fits s pc ctl endBar
  obtain ⟨u,put,uPc,uCtrl,fu,slots⟩:=storeBar a p (k+1) b v align bound (by omega) cap small aPc aCtrl best idx ((fa .x16 (by decide)).trans base)
  obtain ⟨t,m,cc,done,limit2,tPc,ctrl,next,ft,mt⟩:=residual u (k+1) b v (by omega) cap small fits price uPc uCtrl
    ((fu .x5 (by decide)).trans best) ((fu .x17 (by decide)).trans idx)
  refine ⟨t,_,_,(start.trans put).trans done,by omega,?_,ctrl,next,?_,⟨?_,?_,?_⟩⟩
  · by_cases singleton:k=0
    · subst k;exact tPc
    · rw [if_neg singleton];rw [if_neg (by omega : ¬k+1=1)] at tPc;exact tPc
  · intro r hr
    exact (ft r ((by intro r;cases r <;> decide : ∀r, r ∉ barMods → r ∉ exitMods) r hr)).trans
      ((fu r ((by intro r;cases r <;> decide : ∀r, r ∉ barMods → r ∉ [.x7,.x10]) r hr)).trans
      (fa r ((by intro r;cases r <;> decide : ∀r, r ∉ barMods → r ∉ (.x17::dynamic)) r hr)))
  · exact (readFrame mt _).trans slots.value
  · intro i si di;exact (readFrame mt _).trans ((slots.other _ si di).trans (readFrame ma _))
  · intro x ex;exact (mt x).trans ((slots.outside x ex).trans (ma x))
#print axioms digit
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure Bars (s:MachineState)(p n:Nat)(a b c d:Nat) : Prop where
  digits:Simplex.unrank 4 186 n=[d,c,b,a]
  ab:a<b
  bc:b<c
  cd:c<d
  largest:d<186
  A:s.getWord32 (barAddr p 0)=.ofNat 32 a
  B:s.getWord32 (barAddr p 1)=.ofNat 32 b
  C:s.getWord32 (barAddr p 2)=.ofNat 32 c
  D:s.getWord32 (barAddr p 3)=.ofNat 32 d

theorem allBars (s:MachineState)(p n:Nat)(rank:n<simplexRadix)(align:p%8=0)(room:p≤0xe00000)
 (pc:s.pc=0x2650#64)(ctl:Control s 4 n)(endBar:s.getReg .x7=word 185)(base:s.getReg .x16=word (p+120)) :
 ∃t m fee,Steps verifyImage s m fee t ∧ fee≤1796 ∧ t.pc=0x2720#64 ∧ RegsPreserved barMods s t ∧
  MemEqOutside (scratch p) s t ∧ ∃a b c d,Bars t p n a b c d:=by
  let v4:=n
  let l4:=186
  let s4:=s
  have valid4:v4<l4.choose 4:=by change n < (186:Nat).choose 4;rw [Simplex.radix];exact rank
  have fits4:v4<2^31:=by change n<48277230 at rank;dsimp [v4];omega
  have room4:(4:Nat)≤l4:=by decide
  have above4:l4≤186:=by decide
  have pc4:=pc
  have bx4:=base
  have h4:=ctl
  have end4:=endBar
  let l3:=Simplex.lowerBound 4 v4 l4
  let v3:=v4-l3.choose 4
  obtain ⟨minimum3,order3,cost3,valid3⟩:=selected 3 l4 v4 above4 valid4
  change 3≤l3 at minimum3;change l3<l4 at order3;change v3<l3.choose 3 at valid3
  obtain ⟨s3,m3,c3,r3,budget3,ip3,h3,bnd3,regs3,put3⟩:=digit 3 l4 v4 p (by decide)
    room4 above4 valid4 fits4 align room s4 pc4 h4 end4 bx4
  have room3:3≤l3:=minimum3
  have above3:l3≤186:=by omega
  have fits3:v3<2^31:=by dsimp only [v3];omega
  have pc3:s3.pc=0x2650#64:=ip3
  have end3:s3.getReg .x7=word (l3-1):=bnd3 (by change 0<l3;omega)
  have bx3:s3.getReg .x16=word (p+120):=(regs3 .x16 (by decide)).trans bx4
  let l2:=Simplex.lowerBound 3 v3 l3
  let v2:=v3-l2.choose 3
  obtain ⟨minimum2,order2,cost2,valid2⟩:=selected 2 l3 v3 above3 valid3
  change 2≤l2 at minimum2;change l2<l3 at order2;change v2<l2.choose 2 at valid2
  obtain ⟨s2,m2,c2,r2,budget2,ip2,h2,bnd2,regs2,put2⟩:=digit 2 l3 v3 p (by decide)
    room3 above3 valid3 fits3 align room s3 pc3 h3 end3 bx3
  have room2:2≤l2:=minimum2
  have above2:l2≤186:=by omega
  have fits2:v2<2^31:=by dsimp only [v2];omega
  have pc2:s2.pc=0x2650#64:=ip2
  have end2:s2.getReg .x7=word (l2-1):=bnd2 (by change 0<l2;omega)
  have bx2:s2.getReg .x16=word (p+120):=(regs2 .x16 (by decide)).trans bx3
  let l1:=Simplex.lowerBound 2 v2 l2
  let v1:=v2-l1.choose 2
  obtain ⟨minimum1,order1,cost1,valid1⟩:=selected 1 l2 v2 above2 valid2
  change 1≤l1 at minimum1;change l1<l2 at order1;change v1<l1.choose 1 at valid1
  obtain ⟨s1,m1,c1,r1,budget1,ip1,h1,bnd1,regs1,put1⟩:=digit 1 l2 v2 p (by decide)
    room2 above2 valid2 fits2 align room s2 pc2 h2 end2 bx2
  have room1:1≤l1:=minimum1
  have above1:l1≤186:=by omega
  have fits1:v1<2^31:=by dsimp only [v1];omega
  have pc1:s1.pc=0x2650#64:=ip1
  have end1:s1.getReg .x7=word (l1-1):=bnd1 (by change 0<l1;omega)
  have bx1:s1.getReg .x16=word (p+120):=(regs1 .x16 (by decide)).trans bx2
  let l0:=Simplex.lowerBound 1 v1 l1
  let v0:=v1-l0.choose 1
  obtain ⟨minimum0,order0,cost0,valid0⟩:=selected 0 l1 v1 above1 valid1
  change 0≤l0 at minimum0;change l0<l1 at order0;change v0<l0.choose 0 at valid0
  obtain ⟨s0,m0,c0,r0,budget0,ip0,h0,bnd0,regs0,put0⟩:=digit 0 l1 v1 p (by decide)
    room1 above1 valid1 fits1 align room s1 pc1 h1 end1 bx1
  refine ⟨s0,_,_,((r3.trans r2).trans r1).trans r0,by omega,ip0,fun r h=>(regs0 r h).trans ((regs1 r h).trans ((regs2 r h).trans (regs3 r h))),
    ((put3.outside.trans put2.outside).trans put1.outside).trans put0.outside,l0,l1,l2,l3,⟨rfl,order0,order1,order2,order3,put0.value,?_,?_,?_⟩⟩
  · exact (put0.other 1 (by decide) (by decide)).trans put1.value
  · exact (put0.other 2 (by decide) (by decide)).trans ((put1.other 2 (by decide) (by decide)).trans put2.value)
  · exact (put0.other 3 (by decide) (by decide)).trans ((put1.other 3 (by decide) (by decide)).trans ((put2.other 3 (by decide) (by decide)).trans put3.value))
#print axioms allBars
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 550000
def fourBars (a b c d:Nat) (i:Fin 4):Nat:=match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem read_after_scratch {s u t:MachineState}{p:Nat}(same:∀x,u.getMem x=s.getMem x)
    (fr:MemEqOutside (scratch p) u t)(x:Word)(hi:p+136≤(alignToDword x).toNat):
    t.getWord32 x=s.getWord32 x:=by
  unfold MachineState.getWord32
  rw [fr, same]
  intro q hq;change q∈[(p+120,p+136)] at hq;rw [List.mem_singleton] at hq;subst q;right;exact hi

theorem Bars.source {s u t:MachineState}{p rank:Nat}{r:Bool}{rem:Fin 4→Nat}{a b c d:Nat}
    (h:Input p rank r rem s)(same:∀x,u.getMem x=s.getMem x)(fr:MemEqOutside (scratch p) u t)
    (bars:Bars t p rank a b c d) : Source t p r (fourBars a b c d) rem:=by
  have ub:=h.upper;have align:=h.align
  have ab:=bars.ab;have bc:=bars.bc;have cd:=bars.cd;have largest:=bars.largest
  refine ⟨h.lower,ub,align,?_,?_,?_,?_,h.limited⟩
  · intro j;fin_cases j
    · exact bars.A
    · exact bars.B
    · exact bars.C
    · exact bars.D
  · intro j;apply Eq.trans (read_after_scratch same fr _ ?_) (h.remainders j)
    let x:=word (p+136+4*j.val)
    have small:=j.isLt
    have ax:x.toNat=p+136+4*j.val:=Nat.mod_eq_of_lt (by omega)
    have a1:=alignToDword_add_byteOffset x;have a2:=byteOffset_lt_8 x
    have a3:=byteOffset_eq x
    change p+136≤(alignToDword x).toNat
    omega
  · intro j;apply Eq.trans (read_after_scratch same fr _ ?_) (h.tableWords j)
    have :0xffc510≤(alignToDword (word (tableAddr r+4*j.val))).toNat:=by cases r <;> fin_cases j <;> decide
    change p+136≤(alignToDword (word (tableAddr r+4*j.val))).toNat
    omega
  · intro j;fin_cases j
    · change a≤185;omega
    · change b≤185;omega
    · change c≤185;omega
    · exact Nat.le_of_lt_succ largest
#print axioms Bars.source
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem writeAll (s:MachineState)(p n a b c d:Nat)(r:Bool)(rem:Fin 4→Nat)(bars:Bars s p n a b c d)
    (src:Source s p r (fourBars a b c d) rem)(pc:s.pc=0x2720#64)
    (stack:s.getReg .x2=word p)(out:s.getReg .x11=0x1c1068#64)(tab:s.getReg .x13=word (tableAddr r)):
    ∃t,Steps verifyImage s 37 49 t ∧ (∀j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j) ∧
        MemEqOutside outputs s t ∧ accepted t r n rem:=by
  let bs:=fourBars a b c d
  have ab:bs 0<bs 1:=bars.ab
  have bc:bs 1<bs 2:=bars.bc
  have cd:bs 2<bs 3:=bars.cd
  have maxD:bs 3≤185:=Nat.le_of_lt_succ bars.largest
  obtain ⟨t0,step0,pc0,reg0,write0,dig1,prior1,zero⟩:=Field0.write s p r bs rem pc src stack out tab ab
  have fr0:=write0.frame (by decide)
  have src1:=src.transfer fr0
  have p0_2:=(reg0 .x2 (by decide)).trans stack
  have p0_11:=(reg0 .x11 (by decide)).trans out
  have p0_13:=(reg0 .x13 (by decide)).trans tab
  obtain ⟨t1,step1,pc1,reg1,write1,dig2,prior2⟩:=Field1.write t0 p r bs rem (bs 1-bs 0-1) pc0 src1 p0_2 p0_11 p0_13 dig1 (by omega) prior1 bc
  have fr1:=write1.frame (by decide)
  have src2:=src1.transfer fr1
  have p1_2:=(reg1 .x2 (by decide)).trans p0_2
  have p1_11:=(reg1 .x11 (by decide)).trans p0_11
  have p1_13:=(reg1 .x13 (by decide)).trans p0_13
  obtain ⟨t2,step2,pc2,reg2,write2,dig3,prior3⟩:=Field2.write t1 p r bs rem (bs 2-bs 1-1) pc1 src2 p1_2 p1_11 p1_13 dig2 (by omega) prior2 cd
  have fr2:=write2.frame (by decide)
  have src3:=src2.transfer fr2
  have p2_2:=(reg2 .x2 (by decide)).trans p1_2
  have p2_11:=(reg2 .x11 (by decide)).trans p1_11
  have p2_13:=(reg2 .x13 (by decide)).trans p1_13
  obtain ⟨t3,step3,pc3,reg3,write3⟩:=Field3.write t2 p r bs rem (bs 3-bs 2-1) pc2 src3 p2_2 p2_11 p2_13 dig3 (by omega)
  have fr3:=write3.frame (by decide)
  refine ⟨t3,((step0.trans step1).trans step2).trans step3,?_,((fr0.trans fr1).trans fr2).trans fr3,pc3,?_,?_,?_⟩
  · intro j hj;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact (reg3 _ (by decide)).trans ((reg2 _ (by decide)).trans ((reg1 _ (by decide)).trans (reg0 _ (by decide))))
  · exact (reg3 _ (by decide)).trans ((reg2 _ (by decide)).trans ((reg1 _ (by decide)).trans zero))
  · exact (reg3 _ (by decide)).trans p2_11
  · intro j;unfold Simplex.decode4;rw [bars.digits];fin_cases j
    · exact (write3.off (outAddr 0) (by decide)).trans ((write2.off (outAddr 0) (by decide)).trans ((write1.off (outAddr 0) (by decide)).trans (write0.out)))
    · exact (write3.off (outAddr 1) (by decide)).trans ((write2.off (outAddr 1) (by decide)).trans (write1.out))
    · exact (write3.off (outAddr 2) (by decide)).trans (write2.out)
    · exact write3.out
#print axioms writeAll
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem run1855 : Run 1855:=by
  intro p n r rem s input
  obtain ⟨u,n0,init,c0,kept0,same,gate⟩:=setUp p n r rem s input
  by_cases ok:n<simplexRadix
  · rw [if_pos ok] at gate
    obtain ⟨pc,ctl,endBar,base⟩:=gate
    obtain ⟨t,n1,c1,scan,cap,ip,regs,fr,a,b,c,d,bars⟩:=allBars u p n ok input.align input.upper pc ctl endBar base
    have src:=bars.source input same fr
    obtain ⟨v,fields,keep,fr2,result⟩:=writeAll t p n a b c d r rem bars src ip
      ((regs _ (by decide)).trans ((kept0 _ (by decide)).trans input.stack))
      ((regs _ (by decide)).trans ((kept0 _ (by decide)).trans input.out))
      ((regs _ (by decide)).trans ((kept0 _ (by decide)).trans input.table))
    refine ⟨v,_,_,(init.trans scan).trans fields,by omega,?_,?_,by simpa only [if_pos ok] using result⟩
    · intro j hj;apply (keep j hj).trans
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj;rcases hj with rfl|rfl|rfl <;>
        exact (regs _ (by decide)).trans (kept0 _ (by decide))
    · intro x outside
      have ofr:∀z∈outputs,x.toNat<z.1 ∨ z.2≤x.toNat:=fun z hz=>outside z (List.mem_cons_of_mem _ hz)
      have sfr:∀z∈scratch p,x.toNat<z.1 ∨ z.2≤x.toNat:=by
        intro z hz;change z∈[(p+120,p+136)] at hz;rw [List.mem_singleton] at hz;subst z
        exact outside _ (List.mem_cons_self ..)
      exact (fr2 x ofr).trans ((fr x sfr).trans (same x))
  · rw [if_neg ok] at gate
    refine ⟨u,_,_,init,by omega,?_,fun x _=>same x,by simpa only [if_neg ok] using gate⟩
    intro j hj;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact kept0 _ (by decide)

theorem run : Run 1900:=by
  intro p n r rem s h
  obtain ⟨t,k,c,exec,cap,regs,fr,out⟩:=run1855 p n r rem s h
  exact ⟨t,k,c,exec,by omega,regs,fr,out⟩
#print axioms run1855
#print axioms run
end ShrincsGolfCandidate.Caps2833.WireQuotaSimplex
end
