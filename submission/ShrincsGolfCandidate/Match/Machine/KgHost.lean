import ShrincsGolfCandidate.Match.Machine.KgStream
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
section
set_option Elab.async false
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
private theorem uopCommutative_sound {op:BinOp} (h:uopCommutative op=true)
    (a b:Word):op.eval a b=op.eval b a:=by
 cases op <;> simp [uopCommutative] at h
 · exact BitVec.add_comm a b
 · exact BitVec.and_comm a b
 · exact BitVec.or_comm a b
 · exact BitVec.xor_comm a b
 · exact BitVec.mul_comm a b
 · apply BVE
   change (rv64_mulhu a b).toNat=(rv64_mulhu b a).toNat
   simp only [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat,
    Nat.mul_comm a.toNat b.toNat]
abbrev VM_UOPS:Word:=0xf80000#64
abbrev VM_REGS:Word:=0xf825d0#64
structure HostMatches (uops:List (BitVec 64))
    (h g:MachineState):Prop where
 pcH   : h.pc=PC_VM_FETCH
 s0H   : h.getReg .x8=0xf7e000#64
 s1H   : h.getReg .x9=VM_REGS
 s2H   : h.getReg .x18=g.pc
 s4H   : h.getReg .x21=PC_DECODE_LINK
 uopsH:∀ (idx:Nat) (hi:idx < uops.length),
  h.getMem (VM_UOPS+W64 (8*idx))=uops[idx]'hi
 regsH:∀ r:Reg,h.getMem (VM_REGS+W64 (8*vmSlot r))=g.getReg r
 memH  : ∀ a:Word,SafeWord a -> h.getMem a=g.getMem a
private theorem safeWord_alignToDword {a:Word} (h:SafeWord a):SafeWord (alignToDword a):=by
 have hal:=alignToDword_toNat a
 rcases h with hlt | hge
 · left;om
 · right;unfold VM_HI at *;om
theorem setMem_getMem_ne (s:MachineState) {a b:Word} (v:Word) (hne:b ≠ a) :
    (s.setMem a v).getMem b=s.getMem b:=by
 simp [MachineState.setMem,MachineState.getMem,hne]
private theorem setMem_getMem_self (s:MachineState) (a v:Word):(s.setMem a v).getMem a=v:=by
 simp [MachineState.setMem,MachineState.getMem]
private theorem vmSlot_lt (r:Reg):vmSlot r < 32:=by
 cases r <;> dc
private theorem getReg_x0_eq_zero (s:MachineState):s.getReg .x0=0#64:=rfl
theorem HostMatches.getByte_eq {uops h g} (hm:HostMatches uops h g)
    {a:Word} (ha:SafeWord a):h.getByte a=g.getByte a:=by
 unfold MachineState.getByte
 rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
theorem HostMatches.read_eq {uops h g} (hm:HostMatches uops h g)
    (lk:LoadKind) {a:Word} (ha:SafeWord a):lk.read h a=lk.read g a:=by
 cases lk <;> simp only [LoadKind.read,MachineState.getWord32,MachineState.getHalfword,
  MachineState.getByte]
 · exact hm.memH a ha
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
 · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
theorem HostMatches.readBuffer_eq {uops h g} (hm:HostMatches uops h g)
    {base len:Nat} (hs:base+len ≤ VM_LO \/ (VM_HI ≤ base /\ base+len < 2 ^ 64)) :
    readBuffer h base len=readBuffer g base len:=by
 unfold readBuffer
 congr 1
 apply Finset.sum_congr rfl
 intro i hi
 have hi':i < len:=Finset.mem_range.mp hi
 have hlt:base+i < 2 ^ 64:=by
  rcases hs with h1 | ⟨_,h2⟩ <;> (simp only [VM_LO,VM_HI] at *;om)
 have hsa:SafeWord (W64 (base+i)):=by
  unfold SafeWord
  rw [BVN hlt]
  rcases hs with h1 | ⟨h1,_⟩ <;> (simp only [VM_LO,VM_HI] at *;om)
 rw [hm.getByte_eq hsa]
theorem codeAt_vmKg:CodeAt emuKeygenImage 0x1000#64 vmKgCode :=
 ⟨by dc,by dc,by dc,List.prefix_rfl⟩
theorem vmBlk {cfg:Config} {k len fuel:Nat} {r:Result}
    (hrun:symRun cfg ((vmKgCode.drop k).take len) (PV k) fuel=some r)
    (h:k+len ≤ 148)
    (s:MachineState) (hpc:s.pc=PV k) (ho:r.obligs s) :
    Steps emuKeygenImage s r.steps r.cycles (r.toState s) :=
 symRun_sound hrun (CodeAt.sub codeAt_vmKg k len h) s hpc ho
theorem vm_fetch_word (k:Nat) (w:BitVec 32) (hw:vmKgCode[k]?=some w)
    (s:MachineState) (hpc:s.pc=PV k) :
    fetch emuKeygenImage s=decodeInstruction w :=
 CodeAt.fetch_at codeAt_vmKg k w hw s hpc
private theorem Steps.of_micro {image:Image} {s t:MachineState} {i:Instruction} {m:Micro}
    (hf:fetch image s=some i) (hc:classify i=some m) (he:m.exec s=some t) :
    Steps image s 1 (instructionCycles i) t :=
 Steps.step hf ((classify_sound hc s).trans he) (Steps.refl t)
shrincs_block b_fetch_head:=symRun {} ((vmKgCode.drop 88).take 12) (PV 88) 20
shrincs_block b_fetch_rs2 :=symRun {} ((vmKgCode.drop 100).take 2)  (PV 100) 10
shrincs_block b_vm_disp   :=symRun {} ((vmKgCode.drop 102).take 4)  (PV 102) 10
shrincs_block b_h_jal     :=symRun {} ((vmKgCode.drop 106).take 3)  (PV 106) 10
shrincs_block b_br_taken  :=symRun {} ((vmKgCode.drop 108).take 2)  (PV 108) 10
shrincs_block b_wb_chk    :=symRun {} ((vmKgCode.drop 109).take 1)  (PV 109) 10
shrincs_block b_wb_st     :=symRun {} ((vmKgCode.drop 110).take 3)  (PV 110) 10
shrincs_block b_h_jalr    :=symRun {} ((vmKgCode.drop 145).take 3)  (PV 145) 10
shrincs_block b_h_ecall_ld:=symRun {} ((vmKgCode.drop 132).take 2)  (PV 132) 10
private theorem setReg_x10_setPC_getReg_eq (s:MachineState) (v p:Word) :
    ((s.setReg .x10 v).setPC p).getReg .x10=v:=by
 rw [MGR,MachineState.getReg_setReg_eq (by dc)]
private theorem setReg_x10_setPC_getReg_ne (s:MachineState) (v p:Word) {r:Reg} (hr:r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r=s.getReg r:=by
 cases r <;> first | exact absurd rfl hr | rfl
private theorem setReg_setPC_getMem (s:MachineState) (r:Reg) (v p a:Word) :
    ((s.setReg r v).setPC p).getMem a=s.getMem a:=by
 cases r <;> rfl
private theorem extractByte_eq_extractLsb (u:BitVec 64) (bo:Nat) :
    extractByte u bo=u.extractLsb' (8*bo) 8:=by
 unfold extractByte
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
 congr 1;om
private theorem extractWord32_eq_extractLsb (u:BitVec 64) (wo:Nat) :
    extractWord32 u wo=u.extractLsb' (32*wo) 32:=by
 unfold extractWord32
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
 congr 1;om
private theorem uop_ptr_eq (gpc:Word) (hge:0x1000 ≤ gpc.toNat) (hal:gpc.toNat % 4=0)
    (_hlt:(gpc.toNat - 0x1000) / 4 < 1210) :
    0xf7e000#64+(gpc <<< ((1#64:Word).toNat % 64)) =
     VM_UOPS+W64 (8*((gpc.toNat - 0x1000) / 4)):=by
 have hsh:((1#64:Word).toNat % 64)=1:=by dc
 rw [hsh]
 apply BVE
 simp only [VM_UOPS,BVA,BitVec.toNat_shiftLeft,BVO]
 om
theorem uop_ptr_valid (idx:Nat) (hi:idx < 1210) :
    accessValid (VM_UOPS+W64 (8*idx)) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+1#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+2#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+3#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+4#64) 4=true /\
    (VM_UOPS+W64 (8*idx)).toNat % 8=0:=by
 have hto:(VM_UOPS+W64 (8*idx)).toNat=0xf80000+8*idx:=by
  simp only [VM_UOPS,BVA,BVO];om
 refine ⟨?_,?_,?_,?_,?_,by omega⟩
 · exact accessValid_of_nat _ 1 (by simp only [MEMORY_BYTES];om) (by om)
 · apply accessValid_of_nat _ 1 _ (by om)
   simp only [BVA,BVO,hto,MEMORY_BYTES];om
 · apply accessValid_of_nat _ 1 _ (by om)
   simp only [BVA,BVO,hto,MEMORY_BYTES];om
 · apply accessValid_of_nat _ 1 _ (by om)
   simp only [BVA,BVO,hto,MEMORY_BYTES];om
 · apply accessValid_of_nat _ 4
   · simp only [BVA,BVO,hto,MEMORY_BYTES];om
   · simp only [BVA,BVO,hto];om
theorem reg_ptr_valid (r:Reg) :
    accessValid (VM_REGS+W64 (8*vmSlot r)) 8=true:=by
 have hr:vmSlot r < 32:=vmSlot_lt r
 apply accessValid_of_nat _ 8
  (by simp only [VM_REGS,BVA,BVO,MEMORY_BYTES];om)
  (by simp only [VM_REGS,BVA,BVO];om)
theorem uop_ptr_align (idx:Nat) (_hi:idx < 1210) :
    alignToDword (VM_UOPS+W64 (8*idx)) =
     VM_UOPS+W64 (8*idx):=by
 apply BVE
 rw [alignToDword_toNat]
 simp only [VM_UOPS,BVA,BVO];om
theorem uop_align_ne_reg (idx:Nat) (hi:idx < 1210) (r:Reg) :
    VM_UOPS+W64 (8*idx) ≠ VM_REGS+W64 (8*vmSlot r):=by
 have hr:vmSlot r < 32:=vmSlot_lt r
 intro h
 have ht:=congrArg BitVec.toNat h
 simp only [VM_UOPS,VM_REGS,BVA,BVO] at ht
 om
theorem reg_align_ne_safe (a:Word) (ha:SafeWord a) (r:Reg) :
    a ≠ VM_REGS+W64 (8*vmSlot r):=by
 have hr:vmSlot r < 32:=vmSlot_lt r
 intro h;rw [h] at ha
 rcases ha with hlo | hhi
 · simp only [VM_REGS,VM_LO,BVA,BVO] at hlo;om
 · simp only [VM_REGS,VM_HI,BVA,BVO] at hhi;om
theorem safe_align_ne_uop (a:Word) (ha:SafeWord a) (idx:Nat) (hi:idx < 1210) :
    VM_UOPS+W64 (8*idx) ≠ alignToDword a:=by
 intro h
 have hs:=safeWord_alignToDword ha;rw [← h] at hs
 rcases hs with h1 | h1
 · simp only [VM_UOPS,VM_LO,BVA,BVO] at h1;om
 · simp only [VM_UOPS,VM_HI,BVA,BVO] at h1;om
private theorem vmSlot_inj {a b:Reg} (h:vmSlot a=vmSlot b):a=b:=by
 let inv:Nat -> Reg:=fun n => ([.x0,.x28,.x29,.x30,.x8,.x14,.x15,.x16,.x17,.x24,.x22,.x25,.x1,.x19,.x23,.x3,.x18,.x9,.x21,.x2,.x27,.x26,.x20,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x31]:List Reg).getD n .x0
 have left:∀ r:Reg,inv (vmSlot r)=r:=by intro r;cases r <;> rfl
 exact (left a).symm.trans ((congrArg inv h).trans (left b))
theorem reg_align_ne_reg {r r':Reg} (hne:r' ≠ r) :
    VM_REGS+W64 (8*vmSlot r') ≠ VM_REGS+W64 (8*vmSlot r):=by
 intro h
 have ht:=congrArg BitVec.toNat h
 have hr1:vmSlot r' < 32:=vmSlot_lt r'
 have hr2:vmSlot r < 32:=vmSlot_lt r
 simp only [VM_REGS,BVA,BVO] at ht
 apply hne
 have heq:vmSlot r'=vmSlot r:=by om
 exact vmSlot_inj heq
private theorem byte_and_1_ne_zero (n:Nat) (hn:n < 256) :
    ((W64 n &&& 1#64) != 0#64)=decide (n % 2=1):=by
 have:n < 256:=hn
 interval_cases n <;> dc
private theorem pc_add_op_and_not1 (n:Nat) (hn:n < 256) :
    ((PC_HANDLERS_BASE+W64 n) &&& 0xfffffffffffffffe#64) =
     ((PC_HANDLERS_BASE+W64 (n - n % 2)) &&& ~~~1#64):=by
 have:n < 256:=hn
 interval_cases n <;> dc
private theorem zext_extractByte_eq (u:BitVec 64) (bo:Nat) :
    (extractByte u bo).zeroExtend 64=W64 (u.extractLsb' (8*bo) 8).toNat:=by
 rw [extractByte_eq_extractLsb]
 apply BVE
 simp only [BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth,BVO]
theorem step_fetch_disp {h g:MachineState} {idx:Nat} {u:Word} {rd rs1 rs2:Reg}
    (hm:HostMatches s54KgUops64 h g)
    (hpc_idx:0x1000 ≤ g.pc.toNat /\ g.pc.toNat % 4=0 /\ (g.pc.toNat - 0x1000) / 4=idx)
    (hidx:idx < allocatedCode.length)
    (hu_at:u=s54KgUops64[idx]'(by rw [kgUops_len];exact hidx))
    (hrd:uopRd8 u=8*vmSlot rd)
    (hrs1:uopRs1_8 u=8*vmSlot rs1)
    (hrs2:uopRs2_8 u=8*vmSlot rs2) :
    ∃ hd k,k ≤ 18 /\ Steps emuKeygenImage h k k hd /\
     hd.pc=((PC_HANDLERS_BASE+W64 (uopBase u)) &&& ~~~1#64) /\
     hd.getReg .x8 =0xf7e000#64 /\
     hd.getReg .x9 =VM_REGS /\
     hd.getReg .x18=g.pc+4#64 /\
     hd.getReg .x21=PC_DECODE_LINK /\
     hd.getReg .x7 =g.getReg rs1+uopImm u /\
     hd.getReg .x10=g.getReg rs1 /\
     hd.getReg .x11=(if uopUseImm u then uopImm u else g.getReg rs2) /\
     hd.getReg .x28=W64 (8*vmSlot rd) /\
     hd.getReg .x31=uopImm u /\
     (∀ a,hd.getMem a=h.getMem a):=by
 have hptr:0xf7e000#64+(g.pc <<< ((1#64:Word).toNat % 64)) =
     VM_UOPS+W64 (8*idx):=by
  rw [← hpc_idx.2.2]
  exact uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by have hlen:allocatedCode.length=1210:=(by decide +kernel);om)
 have huop_mem:h.getMem (VM_UOPS+W64 (8*idx))=u:=by
  rw [hu_at];exact hm.uopsH idx (by rw [kgUops_len];exact hidx)
 have hv_uop:=uop_ptr_valid idx (by have hlen:allocatedCode.length=1210:=(by decide +kernel);om)
 have hv_rs1:=reg_ptr_valid rs1
 have hv_rs2:=reg_ptr_valid rs2
 have h_b0:(extractByte u 0).zeroExtend 64=W64 (uopOp u) :=
  zext_extractByte_eq u 0
 have h_b1:(extractByte u 1).zeroExtend 64=W64 (8*vmSlot rd):=by
  rw [zext_extractByte_eq u 1];exact congrArg (W64) hrd
 have h_b2:(extractByte u 2).zeroExtend 64=W64 (8*vmSlot rs1):=by
  rw [zext_extractByte_eq u 2];exact congrArg (W64) hrs1
 have h_b3:(extractByte u 3).zeroExtend 64=W64 (8*vmSlot rs2):=by
  rw [zext_extractByte_eq u 3];exact congrArg (W64) hrs2
 have h_w1:(extractWord32 u 1).signExtend 64=uopImm u:=by
  rw [extractWord32_eq_extractLsb u 1];rfl
 have hobl1:b_fetch_head.res.obligs h:=by
  simp only [Result.obligs,b_fetch_head.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
   BinOp.eval,UnOp.eval,LoadKind.fromWord,hm.s0H,hm.s1H,hm.s2H,hptr,huop_mem,
   h_b2,BVZ]
  exact ⟨hv_rs1,hv_uop.2.2.2.2.1,hv_uop.2.2.2.1,hv_uop.2.2.1,hv_uop.2.1,hv_uop.2.2.2.2.2,hv_uop.1⟩
 have st1:=vmBlk b_fetch_head (by dc) h hm.pcH hobl1
 set h1:=b_fetch_head.res.toState h
 have h1_s0:h1.getReg .x8 =0xf7e000#64:=hm.s0H
 have h1_s1:h1.getReg .x9 =VM_REGS:=hm.s1H
 have h1_s2:h1.getReg .x18=g.pc:=hm.s2H
 have h1_s4:h1.getReg .x21=PC_DECODE_LINK:=hm.s4H
 have h1_mem:∀ a,h1.getMem a=h.getMem a:=fun _ => rfl
 have h1_t1:h1.getReg .x6=W64 (uopOp u):=by
  change (extractByte (h.getMem (h.getReg .x8+(h.getReg .x18 <<< ((1#64:Word).toNat % 64)))) 0).zeroExtend 64=_
  rw [hm.s0H,hm.s2H,hptr,huop_mem,h_b0]
 have h1_t3:h1.getReg .x28=W64 (8*vmSlot rd):=by
  change (extractByte (h.getMem (h.getReg .x8+(h.getReg .x18 <<< ((1#64:Word).toNat % 64)))) 1).zeroExtend 64=_
  rw [hm.s0H,hm.s2H,hptr,huop_mem,h_b1]
 have h1_t5:h1.getReg .x30=W64 (8*vmSlot rs2):=by
  change (extractByte (h.getMem (h.getReg .x8+(h.getReg .x18 <<< ((1#64:Word).toNat % 64)))) 3).zeroExtend 64=_
  rw [hm.s0H,hm.s2H,hptr,huop_mem,h_b3]
 have h1_t6:h1.getReg .x31=uopImm u:=by
  change (extractWord32 (h.getMem (h.getReg .x8+(h.getReg .x18 <<< ((1#64:Word).toNat % 64)))) 1).signExtend 64=_
  rw [hm.s0H,hm.s2H,hptr,huop_mem,h_w1]
 have h1_a0:h1.getReg .x10=g.getReg rs1:=by
  change h.getMem (h.getReg .x9+(extractByte (h.getMem (h.getReg .x8+(h.getReg .x18 <<< ((1#64:Word).toNat % 64)))) 2).zeroExtend 64)=_
  rw [hm.s0H,hm.s1H,hm.s2H,hptr,huop_mem,h_b2,hm.regsH rs1]
 have h1_a1:h1.getReg .x11=uopImm u:=h1_t6
 have h1_pc_eq:h1.pc=if uopUseImm u then PV 102 else PV 100:=by
  simp only [h1,Result.toState_pc,b_fetch_head.res,E.eval,BinOp.eval,CmpOp.eval,
   UnOp.eval,LoadKind.fromWord,Addr.eval,hm.s0H,hm.s2H,hptr,huop_mem,h_b0]
  rw [byte_and_1_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt]
  unfold uopUseImm;split <;> dc
 have hreach_disp :
     ∃ h2 k2,k2 ≤ 14 /\ Steps emuKeygenImage h k2 k2 h2 /\
     h2.pc=PV 102 /\
     h2.getReg .x8 =0xf7e000#64 /\
     h2.getReg .x9 =VM_REGS /\
     h2.getReg .x18=g.pc /\
     h2.getReg .x21=PC_DECODE_LINK /\
     h2.getReg .x6 =W64 (uopOp u) /\
     h2.getReg .x10=g.getReg rs1 /\
     h2.getReg .x11=(if uopUseImm u then uopImm u else g.getReg rs2) /\
     h2.getReg .x28=W64 (8*vmSlot rd) /\
     h2.getReg .x31=uopImm u /\
     (∀ a,h2.getMem a=h.getMem a):=by
  cases himm:uopUseImm u
  · rw [himm] at h1_pc_eq
    have hobl2:b_fetch_rs2.res.obligs h1:=by
     simp only [Result.obligs,b_fetch_rs2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h1_s1,h1_t5,BVZ]
     exact hv_rs2
    have st2:=vmBlk b_fetch_rs2 (by dc) h1 h1_pc_eq hobl2
    refine ⟨b_fetch_rs2.res.toState h1,14,le_rfl,st1.trans st2,rfl,
     h1_s0,h1_s1,h1_s2,h1_s4,h1_t1,h1_a0,?_,h1_t3,h1_t6,fun _ => rfl⟩
    change h1.getMem (h1.getReg .x9+h1.getReg .x30)=g.getReg rs2
    rw [h1_s1,h1_t5,h1_mem,hm.regsH rs2]
  · rw [himm] at h1_pc_eq
    exact ⟨h1,12,by dc,st1,h1_pc_eq,
     h1_s0,h1_s1,h1_s2,h1_s4,h1_t1,h1_a0,h1_a1,h1_t3,h1_t6,h1_mem⟩
 obtain ⟨h2,k2,hk2,st12,h2_pc,h2_s0,h2_s1,h2_s2,h2_s4,
         h2_t1,h2_a0,h2_a1,h2_t3,h2_t6,h2_mem⟩:=hreach_disp
 have st3:=vmBlk b_vm_disp (by dc) h2 h2_pc trivial
 set h3:=b_vm_disp.res.toState h2
 have h3_pc:h3.pc=((PC_HANDLERS_BASE+W64 (uopBase u)) &&& ~~~1#64):=by
  change (h2.getReg .x21+h2.getReg .x6+208#64) &&& 0xfffffffffffffffe#64=_
  rw [h2_s4,h2_t1,add_right_comm PC_DECODE_LINK _ (208#64:Word),
   show PC_DECODE_LINK+208#64=PC_HANDLERS_BASE from rfl]
  exact pc_add_op_and_not1 (uopOp u) (u.extractLsb' 0 8).isLt
 have h3_t2:h3.getReg .x7=g.getReg rs1+uopImm u:=by
  change h2.getReg .x10+h2.getReg .x31=_
  exact congrArg₂ (·+·) h2_a0 h2_t6
 refine ⟨h3,k2+4,by om,
  Steps.of_eq (st12.trans st3)
   (by dsimp only [b_vm_disp.res])
   (by dsimp only [b_vm_disp.res]),
  h3_pc,h2_s0,h2_s1,?_,h2_s4,h3_t2,h2_a0,h2_a1,h2_t3,h2_t6,fun a => h2_mem a⟩
 change h2.getReg .x18+4#64=g.pc+4#64;rw [h2_s2]
theorem step_vm_wb {h h0 g:MachineState} {rd:Reg} {val newpc:Word}
    (hm0:HostMatches s54KgUops64 h0 g)
    (hpc:h.pc=PC_VM_WB)
    (hs0:h.getReg .x8=0xf7e000#64)
    (hs1:h.getReg .x9=VM_REGS)
    (hs2:h.getReg .x18=newpc)
    (hs4:h.getReg .x21=PC_DECODE_LINK)
    (ha0:h.getReg .x10=val)
    (ht3:h.getReg .x28=W64 (8*vmSlot rd))
    (hmem:∀ a,h.getMem a=h0.getMem a) :
    ∃ h' k,k ≤ 4 /\ Steps emuKeygenImage h k k h' /\
     HostMatches s54KgUops64 h' ((g.setReg rd val).setPC newpc):=by
 have st1:=vmBlk b_wb_chk (by dc) h hpc trivial
 set h1:=b_wb_chk.res.toState h
 have h1_mem:∀ a,h1.getMem a=h0.getMem a:=hmem
 by_cases hrd0:rd=.x0
 · subst hrd0
   have h1_pc:h1.pc=PC_VM_FETCH:=by
    simp only [h1,Result.toState_pc,b_wb_chk.res,E.eval,CmpOp.eval,ht3];dc
   refine ⟨h1,1,by dc,st1,?_⟩
   exact {
    pcH:=h1_pc,s0H:=hs0,s1H:=hs1,s2H:=hs2,s4H:=hs4
    uopsH:=fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
    regsH:=fun r => by
     rw [h1_mem,hm0.regsH r,MGR]
     simp [MachineState.setReg]
    memH:=fun a ha => (h1_mem a).trans (hm0.memH a ha) }
 · have hne0:W64 (8*vmSlot rd) ≠ 0#64:=by
    have hrlt:vmSlot rd < 32:=vmSlot_lt rd
    have hrpos:vmSlot rd ≠ 0:=by intro h0;apply hrd0;cases rd <;> simp_all [vmSlot]
    intro h;have ht:=congrArg BitVec.toNat h;simp at ht;om
   have h1_pc:h1.pc=PV 110:=by
    simp only [h1,Result.toState_pc,b_wb_chk.res,E.eval,CmpOp.eval,ht3,
     beq_iff_eq,hne0,↓reduceIte];dc
   have h1_s1:h1.getReg .x9=VM_REGS:=hs1
   have h1_t3:h1.getReg .x28=W64 (8*vmSlot rd):=ht3
   have h1_a0:h1.getReg .x10=val:=ha0
   have hobl2:b_wb_st.res.obligs h1:=by
    simp only [Result.obligs,b_wb_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
     BinOp.eval,h1_s1,h1_t3,BVZ]
    exact reg_ptr_valid rd
   have st2:=vmBlk b_wb_st (by dc) h1 h1_pc hobl2
   set h2:=b_wb_st.res.toState h1
   have h2_mem:∀ a,h2.getMem a =
       if a=VM_REGS+W64 (8*vmSlot rd) then val else h0.getMem a:=by
    intro a
    simp only [h2,Result.toState_getMem,b_wb_st.res,memEval,Addr.eval,E.eval,
     BinOp.eval,h1_s1,h1_t3,h1_a0,BVZ,h1_mem]
   refine ⟨h2,4,le_rfl,
    Steps.of_eq (st1.trans st2) (by dsimp only [b_wb_chk.res,b_wb_st.res])
     (by dsimp only [b_wb_chk.res,b_wb_st.res]),?_⟩
   exact {
    pcH:=rfl,s0H:=hs0,s1H:=hs1,s2H:=hs2,s4H:=hs4
    uopsH:=fun idx hi => by
     have hi1210:idx < 1210:=by have hlen:s54KgUops64.length=1210:=(by decide +kernel);om
     rw [h2_mem,if_neg (uop_align_ne_reg idx hi1210 rd)];exact hm0.uopsH idx hi
    regsH:=fun r => by
     rw [h2_mem,MGR]
     by_cases hr:r=rd
     · subst hr;rw [if_pos rfl,MachineState.getReg_setReg_eq hrd0]
     · rw [if_neg (reg_align_ne_reg hr),hm0.regsH r,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    memH:=fun a ha => by
     rw [h2_mem,if_neg (reg_align_ne_safe a ha rd),setReg_setPC_getMem]
     exact hm0.memH a ha }
theorem step_vm_br_taken {h h0 g:MachineState} {imm:Word}
    (hm0:HostMatches s54KgUops64 h0 g)
    (hpc:h.pc=PC_VM_BR_TAKEN)
    (hs0:h.getReg .x8=0xf7e000#64)
    (hs1:h.getReg .x9=VM_REGS)
    (hs2:h.getReg .x18=g.pc+4#64)
    (hs4:h.getReg .x21=PC_DECODE_LINK)
    (ht3:h.getReg .x28=0#64)
    (ht6:h.getReg .x31=imm)
    (hmem:∀ a,h.getMem a=h0.getMem a) :
    ∃ h',Steps emuKeygenImage h 2 2 h' /\
     HostMatches s54KgUops64 h' (g.setPC (g.pc+(imm+4#64))):=by
 have st:=vmBlk b_br_taken (by dc) h hpc trivial
 set h1:=b_br_taken.res.toState h
 have h1_mem:∀ a,h1.getMem a=h0.getMem a:=hmem
 have h1_pc:h1.pc=PC_VM_FETCH:=by
  simp only [h1,Result.toState_pc,b_br_taken.res,E.eval,CmpOp.eval,ht3];dc
 refine ⟨h1,st,?_⟩
 exact {
  pcH:=h1_pc,s0H:=hs0,s1H:=hs1
  s2H:=by
   change h.getReg .x18+h.getReg .x31=g.pc+(imm+4#64)
   rw [hs2,ht6];bv_omega
  s4H:=hs4
  uopsH:=fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
  regsH:=fun r => (h1_mem _).trans (hm0.regsH r)
  memH:=fun a ha => (h1_mem a).trans (hm0.memH a ha) }
private theorem step_j_at {k:Nat} {w:BitVec 32} {tgt:Word} {off:BitVec 21} {h:MachineState}
    (hw:vmKgCode[k]?=some w) (hd:decodeInstruction w=some (.base (.JAL .x0 off)))
    (hpc:h.pc=PV k) (htgt:PV k+signExtend21 off=tgt) :
    Steps emuKeygenImage h 1 1 (h.setPC tgt):=by
 have hf:fetch emuKeygenImage h=some (.base (.JAL .x0 off)):=(vm_fetch_word k w hw h hpc).trans hd
 have hm:(Micro.jal .x0 (signExtend21 off)).exec h=some (h.setPC tgt):=by
  simp only [Micro.exec,hpc,htgt];rfl
 exact Steps.of_micro hf rfl hm
def aluHandlerOk (k:Nat) (op:BinOp) (cyc:Nat):Bool :=
 match vmKgCode[k]?,vmKgCode[k+1]? with
 | some wa,some wj =>
  match decodeInstruction wa,decodeInstruction wj with
  | some ia,some (.base (.JAL .x0 off)) =>
   match classify ia with
   | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
    op' == op && instructionCycles ia == cyc &&
     PV (k+1)+signExtend21 off == PC_VM_WB
   | _ => false
  | _,_ => false
 | _,_ => false
theorem step_alu_op {k cyc:Nat} {op:BinOp} {h:MachineState}
    (hok:aluHandlerOk k op cyc=true) (hpc:h.pc=PV k) :
    Steps emuKeygenImage h 2 (cyc+1)
     ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC PC_VM_WB):=by
 unfold aluHandlerOk at hok
 split at hok;case h_2 => cases hok
 rename_i wa wj hwa hwj
 split at hok;case h_2 => cases hok
 rename_i ia off hda hdj
 split at hok;case h_2 => cases hok
 rename_i op' hcl
 simp only [Bool.and_eq_true,beq_iff_eq] at hok
 obtain ⟨⟨rfl,hcyc⟩,htgt⟩:=hok
 have hf1:fetch emuKeygenImage h=some ia:=by rw [vm_fetch_word k wa hwa h hpc,hda]
 have st1:=Steps.of_micro hf1 hcl (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h=_ from rfl)
 rw [hcyc] at st1
 set h1:=(h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc+4#64)
 have h1_pc:h1.pc=PV (k+1):=by
  change h.pc+4#64=PV (k+1);rw [hpc];apply BVE
  simp only [PV,BVA,BVO];om
 exact st1.trans (step_j_at hwj hdj h1_pc htgt)
private theorem kg_load_rhs_zero {h g:MachineState} {u:Word}
    (hnu:uopUseImm u=false)
    (ha:h.getReg .x11=(if uopUseImm u then uopImm u else g.getReg .x0)) :
    h.getReg .x11=0#64:=by
 simpa only [hnu,Bool.false_eq_true,↓reduceIte,getReg_x0_eq_zero] using ha
private def kgLoadTail:LoadKind -> BinOp
 | .d => .sll
 | .wu => .srl
 | _ => .or
private theorem kgLoadTail_zero (lk:LoadKind) (v:Word) :
    (kgLoadTail lk).eval v 0#64=v:=by
 cases lk with
 | d => exact BitVec.shiftLeft_zero v
 | wu => exact BitVec.ushiftRight_zero v
 | _ => exact BitVec.or_zero (x:=v)
private theorem kg_load_double_write (s:MachineState) (v:Word) :
    (s.setReg .x10 v).setReg .x10 v=s.setReg .x10 v:=by
 cases s
 simp [MachineState.setReg] <;> funext i <;> split <;> simp_all
private theorem kg_load_tail_state (lk:LoadKind) (s:MachineState) (v p:Word)
    (hz:s.getReg .x11=0#64) :
    let t:=(s.setReg .x10 v).setPC p
    (t.setReg .x10 ((kgLoadTail lk).eval (t.getReg .x10) (t.getReg .x11))).setPC PC_VM_WB =
     (s.setReg .x10 v).setPC PC_VM_WB:=by
 dsimp only
 rw [setReg_x10_setPC_getReg_eq,setReg_x10_setPC_getReg_ne _ _ _ (r:=.x11) (by dc),
  hz,kgLoadTail_zero]
 change ((s.setReg .x10 v).setReg .x10 v).setPC PC_VM_WB=_
 exact congrArg (fun t:MachineState => t.setPC PC_VM_WB) (kg_load_double_write s v)
def loadHandlerOk (k:Nat) (lk:LoadKind):Bool :=
 match vmKgCode[k]? with
 | some wl =>
  match decodeInstruction wl with
  | some il =>
   match classify il with
   | some (.load lk' .x10 .x7 0#64) =>
    lk' == lk && instructionCycles il == 1 && aluHandlerOk (k+1) (kgLoadTail lk') 1
   | _ => false
  | none => false
 | none => false
theorem step_load_op {k:Nat} {lk:LoadKind} {h:MachineState}
    (hok:loadHandlerOk k lk=true) (hpc:h.pc=PV k)
    (hv:accessValid (h.getReg .x7) lk.width=true) (hz:h.getReg .x11=0#64) :
    Steps emuKeygenImage h 3 3
     ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC PC_VM_WB):=by
 unfold loadHandlerOk at hok
 split at hok;case h_2 => cases hok
 rename_i wl hwl
 split at hok;case h_2 => cases hok
 rename_i il hdl
 split at hok;case h_2 => cases hok
 rename_i lk' hcl
 simp only [Bool.and_eq_true,beq_iff_eq] at hok
 obtain ⟨⟨hkind,hcyc⟩,htail⟩:=hok
 subst lk
 have hf1:fetch emuKeygenImage h=some il:=(vm_fetch_word k wl hwl h hpc).trans hdl
 have hm1:(Micro.load lk' .x10 .x7 0#64).exec h =
     some ((h.setReg .x10 (lk'.read h (h.getReg .x7+0#64))).setPC (h.pc+4#64)):=by
  simp only [Micro.exec,BVZ,hv,↓reduceIte];rfl
 have st1:=Steps.of_micro hf1 hcl hm1
 rw [hcyc] at st1
 set h1:=(h.setReg .x10 (lk'.read h (h.getReg .x7+0#64))).setPC (h.pc+4#64)
 have h1_pc:h1.pc=PV (k+1):=by
  change h.pc+4#64=PV (k+1);rw [hpc];apply BVE
  simp only [PV,BVA,BVO];om
 have st2:=step_alu_op htail h1_pc
 have hresult:(h1.setReg .x10 ((kgLoadTail lk').eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB =
     (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC PC_VM_WB:=by
  simpa only [h1,BVZ] using
   kg_load_tail_state lk' h (lk'.read h (h.getReg .x7)) (h.pc+4#64) hz
 rw [hresult] at st2
 exact st1.trans st2
def storeHandlerOk (k:Nat) (sk:StoreKind):Bool :=
 match vmKgCode[k]?,vmKgCode[k+1]? with
 | some w,some wj =>
  match decodeInstruction w,decodeInstruction wj with
  | some i,some (.base (.JAL .x0 off)) =>
   match classify i with
   | some (.store sk' .x7 .x11 0#64) =>
    sk' == sk && instructionCycles i == 1 &&
     PV (k+1)+signExtend21 off == PC_VM_FETCH
   | _ => false
  | _,_ => false
 | _,_ => false
theorem alu_dispatch_ok :
    ∀ b < 164,∀ op,uopBinOp b=some op ->
     ((PC_HANDLERS_BASE+W64 b) &&& ~~~1#64)=PV (106+b / 4) /\
     ∃ cyc ≤ 5,aluHandlerOk (106+b / 4) op cyc=true:=by
 intro b hb op hop
 have hb_cases:b=28 \/ b=44 \/ b=56 \/ b=68 \/ b=80 \/ b=96 \/ b=148 \/
     b=160 \/ b=116 \/ b=124 \/ b=132:=by
  unfold uopBinOp at hop;split at hop <;> simp_all
 rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [uopBinOp,Option.some.injEq] at hop <;> subst hop <;> refine ⟨by dc,?_⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨1,by dc,by decide⟩
 · exact ⟨4,by dc,by decide⟩
 · exact ⟨4,by dc,by decide⟩
 · exact ⟨4,by dc,by decide⟩
 · exact ⟨4,by dc,by decide⟩
theorem load_dispatch_ok :
    ∀ b,52 ≤ b -> b < 80 -> ∀ lk,uopLoadKind b=some lk ->
     ((PC_HANDLERS_BASE+W64 b) &&& ~~~1#64)=PV (106+b / 4) /\
     loadHandlerOk (106+b / 4) lk=true:=by
 intro b hlo hhi lk hlk
 have hb_cases:b=52 \/ b=64 \/ b=76:=by
  unfold uopLoadKind at hlk;split at hlk <;> simp_all
 rcases hb_cases with rfl | rfl | rfl <;>
  simp only [uopLoadKind,Option.some.injEq] at hlk <;> subst hlk <;> dc
private theorem kg_merge_d (v:Word) :
    StoreKind.merge .w v 0 v=v:=by
 unfold StoreKind.merge replaceWord32
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 interval_cases i <;> simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat]
private theorem kg_d_then_w (s:MachineState) (a v:Word) (hv:accessValid a StoreKind.d.width=true) :
    accessValid a StoreKind.w.width=true /\
    ∀ x,(StoreKind.w.write (StoreKind.d.write s a v) a v).getMem x=(StoreKind.d.write s a v).getMem x:=by
 change accessValid a 8=true at hv
 unfold accessValid rangeValid at hv;simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
 have ha:alignToDword a=a:=by
  apply BVE;rw [alignToDword_toNat];om
 have hb:byteOffset a=0:=by rw [byteOffset_eq];om
 constructor
 · change accessValid a 4=true
   unfold accessValid rangeValid;simp only [Bool.and_eq_true,decide_eq_true_eq];om
 intro x
 rw [StoreKind.write_sub _ _ _ _ (by dc),ha,hb]
 change ((s.setMem a v).setMem a _).getMem x=(s.setMem a v).getMem x
 rw [show StoreKind.d.write s a v=s.setMem a v from rfl,setMem_getMem_self,kg_merge_d]
 by_cases hx:x=a
 · subst hx;simp only [setMem_getMem_self]
 · exact setMem_getMem_ne _ _ hx
def KgStoreRun (k:Nat) (sk:StoreKind) (cycles:Nat):Prop :=
 ∀ (h:MachineState),h.pc=PV k -> accessValid (h.getReg .x7) sk.width=true ->
  h.getReg .x28=0#64 ->
  ∃ h',Steps emuKeygenImage h cycles cycles h' /\
   h'.pc=PC_VM_FETCH /\
   (∀ r:Reg,r ≠ .x10 -> h'.getReg r=h.getReg r) /\
   (∀ a:Word,h'.getMem a=(sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a)
def kgHasStore (k:Nat) (sk:StoreKind):Bool :=
 match vmKgCode[k]? with
 | some w =>
  match decodeInstruction w with
  | some i =>
   match classify i with
   | some (.store sk' .x7 .x11 0#64) => sk' == sk && instructionCycles i == 1
   | _ => false
  | none => false
 | none => false
private theorem kg_prepend_store {k cyc:Nat} {sk sk':StoreKind}
    (hok:kgHasStore k sk=true) (next:KgStoreRun (k+1) sk' cyc)
    (collapse:∀ s a v,accessValid a sk.width=true ->
     accessValid a sk'.width=true /\ ∀ x,(sk'.write (sk.write s a v) a v).getMem x=(sk.write s a v).getMem x) :
    KgStoreRun k sk (1+cyc):=by
 intro h hpc hv ht3
 unfold kgHasStore at hok
 split at hok;case h_2 => cases hok
 rename_i w hw
 split at hok;case h_2 => cases hok
 rename_i i hdec
 split at hok;case h_2 => cases hok
 rename_i sk0 hcl
 simp only [Bool.and_eq_true,beq_iff_eq] at hok
 obtain ⟨rfl,hcyc⟩:=hok
 have hf1:fetch emuKeygenImage h=some i:=(vm_fetch_word k w hw h hpc).trans hdec
 have hm1:(Micro.store sk0 .x7 .x11 0#64).exec h =
     some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc+4#64)):=by
  simp only [Micro.exec,BVZ,hv,↓reduceIte];rfl
 have st1:=Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
 set h1:=(sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc+4#64)
 have h1_pc:h1.pc=PV (k+1):=by
  change h.pc+4#64=PV (k+1);rw [hpc];apply BVE
  simp only [PV,BVA,BVO];om
 have hreg:∀ r,h1.getReg r=h.getReg r:=by
  intro r;unfold h1;cases sk0 <;> rfl
 obtain ⟨hv',collapse'⟩:=collapse h (h.getReg .x7) (h.getReg .x11) hv
 obtain ⟨h2,st2,h2pc,h2reg,h2mem⟩:=next h1 h1_pc (by rw [hreg];exact hv') ((hreg _).trans ht3)
 refine ⟨h2,st1.trans st2,h2pc,fun r hr => (h2reg r hr).trans (hreg r),?_⟩
 intro a
 rw [h2mem,hreg,hreg]
 exact Eq.trans (by unfold h1;cases sk' <;> rfl) (collapse' a)
private theorem kg_wb_store {k:Nat} {sk:StoreKind} {op:BinOp}
    (hok:kgHasStore k sk=true) (halu:aluHandlerOk (k+1) op 1=true) :
    KgStoreRun k sk 4:=by
 intro h hpc hv ht3
 unfold kgHasStore at hok
 split at hok;case h_2 => cases hok
 rename_i w hw
 split at hok;case h_2 => cases hok
 rename_i i hdec
 split at hok;case h_2 => cases hok
 rename_i sk0 hcl
 simp only [Bool.and_eq_true,beq_iff_eq] at hok
 obtain ⟨rfl,hcyc⟩:=hok
 have hf1:fetch emuKeygenImage h=some i:=(vm_fetch_word k w hw h hpc).trans hdec
 have hm1:(Micro.store sk0 .x7 .x11 0#64).exec h =
     some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc+4#64)):=by
  simp only [Micro.exec,BVZ,hv,↓reduceIte];rfl
 have st1:=Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
 set h1:=(sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc+4#64)
 have h1_pc:h1.pc=PV (k+1):=by
  change h.pc+4#64=PV (k+1);rw [hpc];apply BVE
  simp only [PV,BVA,BVO];om
 have hreg:∀ r,h1.getReg r=h.getReg r:=by
  intro r;unfold h1;cases sk0 <;> rfl
 have hmem1:∀ a,h1.getMem a=(sk0.write h (h.getReg .x7) (h.getReg .x11)).getMem a:=fun _ => rfl
 have st2:=step_alu_op halu h1_pc
 set h2:=(h1.setReg .x10 (op.eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB
 have h2_t3:h2.getReg .x28=0#64 :=
  (setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans ((hreg _).trans ht3)
 have st3:=vmBlk b_wb_chk (by dc) h2 rfl trivial
 set h3:=b_wb_chk.res.toState h2
 have h3_pc:h3.pc=PC_VM_FETCH:=by
  simp only [h3,Result.toState_pc,b_wb_chk.res,E.eval,CmpOp.eval,h2_t3];dc
 have h3_reg:∀ r,h3.getReg r=h2.getReg r:=by
  intro r;cases r <;> rfl
 have h3_mem:∀ a,h3.getMem a=h2.getMem a:=fun _ => rfl
 refine ⟨h3,Steps.of_eq ((st1.trans st2).trans st3) (by dsimp only [b_wb_chk.res])
     (by dsimp only [b_wb_chk.res]),h3_pc,fun r hr => ?_,fun a => ?_⟩
 · exact (h3_reg r).trans ((setReg_x10_setPC_getReg_ne _ _ _ hr).trans (hreg r))
 · exact (h3_mem a).trans ((setReg_setPC_getMem _ _ _ _ _).trans (hmem1 a))
theorem store_dispatch_ok :
    ∀ b,140 ≤ b -> b < 148 -> ∀ sk:StoreKind,uopStoreKind b=some sk ->
     ((PC_HANDLERS_BASE+W64 b) &&& ~~~1#64)=PV (106+b / 4) /\
     ∃ cyc ≤ 5,KgStoreRun (106+b / 4) sk cyc:=by
 intro b h1 h2 sk hsk
 interval_cases b <;> simp only [uopStoreKind,Option.some.injEq,reduceCtorEq] at hsk <;> subst hsk
 · exact ⟨by dc,5,by dc,kg_prepend_store (by dc)
    (kg_wb_store (op:=.sltu) (by dc) (by dc)) kg_d_then_w⟩
 · exact ⟨by dc,4,by dc,kg_wb_store (op:=.sltu) (by dc) (by dc)⟩
private def firstTest (k:Nat) (op:CmpOp):Bool :=
 match vmKgCode[k]? with
 | some wb =>
  match decodeInstruction wb with
  | some ib =>
   match classify ib with
   | some (.branch op' .x10 .x11 off) =>
    op' == op && instructionCycles ib == 1 && PV k+off == PC_VM_BR_TAKEN
   | _ => false
  | _ => false
 | _ => false
def BranchRun (k:Nat) (op:CmpOp):Prop :=
 ∀ h:MachineState,h.pc=PV k ->
  ∃ n v,n ≤ 4 /\ Steps emuKeygenImage h n n
   (if op.eval (h.getReg .x10) (h.getReg .x11) then h.setPC PC_VM_BR_TAKEN
    else (h.setReg .x10 v).setPC PC_VM_WB)
private theorem branchFirst {k:Nat} {op:CmpOp} (first:firstTest k op=true)
    (miss:∀ h:MachineState,h.pc=PV (k+1) -> op.eval (h.getReg .x10) (h.getReg .x11) ≠ true ->
     ∃ n v,n ≤ 3 /\ Steps emuKeygenImage h n n ((h.setReg .x10 v).setPC PC_VM_WB)) :
    BranchRun k op:=fun h hpc => by
 unfold firstTest at first
 split at first;case h_2 => cases first
 rename_i wb hwb
 split at first;case h_2 => cases first
 rename_i ib hdb
 split at first;case h_2 => cases first
 rename_i op' off hcb
 simp only [Bool.and_eq_true,beq_iff_eq] at first
 obtain ⟨⟨rfl,hcyc⟩,htgt⟩:=first
 have hfb:fetch emuKeygenImage h=some ib:=by rw [vm_fetch_word k wb hwb h hpc,hdb]
 by_cases hcond:op'.eval (h.getReg .x10) (h.getReg .x11)=true
 · refine ⟨1,0,by dc,?_⟩
   rw [if_pos hcond]
   have hmb:(Micro.branch op' .x10 .x11 off).exec h=some (h.setPC PC_VM_BR_TAKEN):=by
    simp only [Micro.exec,hcond,↓reduceIte,hpc,htgt]
   have st1:=Steps.of_micro hfb hcb hmb;rw [hcyc] at st1;exact st1
 · simp only [if_neg hcond]
   have hmb:(Micro.branch op' .x10 .x11 off).exec h=some (h.setPC (h.pc+4#64)):=by
    simp only [Micro.exec,if_neg hcond];rfl
   have st1:=Steps.of_micro hfb hcb hmb;rw [hcyc] at st1
   have h1_pc:(h.setPC (h.pc+4#64)).pc=PV (k+1):=by
    change h.pc+4#64=PV (k+1);rw [hpc];apply BVE
    simp only [PV,BVA,BVO];om
   obtain ⟨n,v,hn,st⟩:=miss _ h1_pc hcond
   exact ⟨1+n,v,by om,st1.trans st⟩
private theorem branchAlu {k:Nat} {op:CmpOp} {a:BinOp} (first:firstTest k op=true)
    (last:aluHandlerOk (k+1) a 1=true):BranchRun k op:=by
 apply branchFirst first
 intro h hp _
 exact ⟨2,_,by dc,step_alu_op last hp⟩
private theorem branchPair {k:Nat} {op next:CmpOp} {a:BinOp} (first:firstTest k op=true)
    (second:firstTest (k+1) next=true) (last:aluHandlerOk (k+2) a 1=true)
    (miss:∀ a b:Word,op.eval a b ≠ true -> next.eval a b ≠ true):BranchRun k op:=by
 apply branchFirst first
 intro h hpc hcond
 have hn:=miss _ _ hcond
 unfold firstTest at second
 split at second;case h_2 => cases second
 rename_i wb hwb
 split at second;case h_2 => cases second
 rename_i ib hdb
 split at second;case h_2 => cases second
 rename_i op' off hcb
 simp only [Bool.and_eq_true,beq_iff_eq] at second
 obtain ⟨⟨rfl,hcyc⟩,_⟩:=second
 have hfb:fetch emuKeygenImage h=some ib:=by rw [vm_fetch_word (k+1) wb hwb h hpc,hdb]
 have hmb:(Micro.branch op' .x10 .x11 off).exec h=some (h.setPC (h.pc+4#64)):=by
  simp only [Micro.exec,if_neg hn];rfl
 have st1:=Steps.of_micro hfb hcb hmb
 rw [hcyc] at st1
 have h1_pc:(h.setPC (h.pc+4#64)).pc=PV (k+2):=by
  change h.pc+4#64=PV (k+2);rw [hpc];apply BVE
  simp only [PV,BVA,BVO];om
 exact ⟨3,_,by dc,st1.trans (step_alu_op last h1_pc)⟩
theorem branch_dispatch_ok :
    ∀ b,36 ≤ b -> b < 96 -> ∀ op,uopCmpOp b=some op ->
     ((PC_HANDLERS_BASE+W64 b) &&& ~~~1#64)=PV (106+b / 4) /\
     BranchRun (106+b / 4) op:=by
 intro b hlo hhi op hop
 have hb_cases:b=88 \/ b=92 \/ b=36 \/ b=40:=by
  unfold uopCmpOp at hop;split at hop <;> simp_all
 rcases hb_cases with rfl | rfl | rfl | rfl <;>
  simp only [uopCmpOp,Option.some.injEq] at hop <;> subst hop <;> refine ⟨by dc,?_⟩
 · apply branchPair (next:=.eq) (a:=.and) (by dc) (by dc) (by dc)
   intro a b h he;simp [CmpOp.eval] at he;subst b;simp [CmpOp.eval,BitVec.ult] at h
 · exact branchAlu (a:=.and) (by dc) (by dc)
 · apply branchPair (next:=.ltu) (a:=.sub) (by dc) (by dc) (by dc)
   intro a b h;simp [CmpOp.eval] at h;subst b;simp [CmpOp.eval,BitVec.ult]
 · exact branchAlu (a:=.sub) (by dc) (by dc)
theorem emu_ordinary_step {h g g':MachineState} {i:Instruction}
    (hm:HostMatches s54KgUops64 h g)
    (hf:fetch allocatedImage g=some i)
    (hs:ordinaryStep g i=some g')
    (hsafe:SafeInstr g i) :
    ∃ h' k c,k ≤ 30 /\ c ≤ 30 /\ Steps emuKeygenImage h k c h' /\
     HostMatches s54KgUops64 h' g':=by
 unfold fetch at hf
 by_cases hgpc:0x1000 ≤ g.pc.toNat /\ g.pc.toNat % 4=0
 case neg => simp [hgpc] at hf
 simp only [hgpc,and_self,↓reduceIte] at hf
 set idx:=(g.pc.toNat - 0x1000) / 4
 cases hget:allocatedImage.code[idx]? with
 | none => rw [hget] at hf;cases hf
 | some w =>
  rw [hget] at hf
  have hidx:idx < allocatedCode.length:=(List.getElem?_eq_some_iff.mp hget).1
  have hw_eq:allocatedCode[idx]'hidx=w:=(List.getElem?_eq_some_iff.mp hget).2
  have hok:=kgUops_ok_get idx hidx
  rw [hw_eq] at hok
  set u:=s54KgUops64[idx]'(by rw [kgUops_len];exact hidx)
  have hu_at:u=s54KgUops64[idx]'(by rw [kgUops_len];exact hidx):=rfl
  have hne_ecall:i ≠ .base .ECALL:=ordinaryStep_ne_ecall hs
  dsimp only at hf
  unfold uopOk at hok
  rw [hf] at hok
  cases hcl:classify i with
  | none =>
   cases i with
   | base j =>
    cases j <;> first | exact absurd rfl hne_ecall | (simp [hcl] at hok)
   | word _ _ _ _ => simp [hcl] at hok
   | sraiw _ _ _ => simp [hcl] at hok
  | some m =>
   have hm_match:uopMatchesMicro idx u m=true:=by
    cases i with
    | base j =>
     cases j <;> first | exact absurd rfl hne_ecall | (simpa [hcl] using hok)
    | word _ _ _ _ => simpa [hcl] using hok
    | sraiw _ _ _ => simpa [hcl] using hok
   have hm_exec:m.exec g=some g':=(classify_sound hcl g).symm.trans hs
   cases m with
   | alu rd op a b =>
    simp only [Micro.exec,Option.some.injEq] at hm_exec;subst hm_exec
    cases a <;> cases b <;> simp [uopMatchesMicro] at hm_match
    case reg.reg rs1 rs2 =>
     obtain ⟨⟨⟨hbop,hnu⟩,hrd⟩,hpair⟩:=hm_match
     obtain ⟨a,b,hrs1,hrs2,hval⟩ :
         ∃ a b:Reg,uopRs1_8 u=8*vmSlot a /\ uopRs2_8 u=8*vmSlot b /\
          op.eval (g.getReg a) (g.getReg b)=op.eval (g.getReg rs1) (g.getReg rs2):=by
      rcases hpair with ⟨h1,h2⟩ | ⟨⟨hc,h1⟩,h2⟩
      · exact ⟨rs1,rs2,h1,h2,rfl⟩
      · exact ⟨rs2,rs1,h1,h2,uopCommutative_sound hc _ _⟩
     have hb24:uopBase u < 164:=by
      unfold uopBinOp at hbop;split at hbop <;> simp_all
     obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
             _,hd_a0,hd_a1,hd_t3,_,hd_mem⟩ :=
      step_fetch_disp hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
     rw [hnu] at hd_a1;simp only [Bool.false_eq_true,↓reduceIte] at hd_a1
     obtain ⟨hpc_alu,cyc,hcyc,halu⟩:=alu_dispatch_ok (uopBase u) hb24 op hbop
     rw [hpc_alu] at hd_pc
     have sta:=step_alu_op halu hd_pc;rw [hd_a0,hd_a1,hval] at sta
     set ha:=(hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
     obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
      step_vm_wb (h:=ha) hm rfl
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s0)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s1)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s2)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s4)
       (setReg_x10_setPC_getReg_eq _ _ _)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_t3) hd_mem
     exact ⟨hf',kd+2+kw,kd+(cyc+1)+kw,by om,by om,(std.trans sta).trans stw,hmf⟩
    case reg.imm rs1 v =>
     obtain ⟨⟨⟨⟨⟨hbop,hu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
     have hb24:uopBase u < 164:=by
      unfold uopBinOp at hbop;split at hbop <;> simp_all
     obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
             _,hd_a0,hd_a1,hd_t3,_,hd_mem⟩ :=
      step_fetch_disp (rs2:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
     rw [hu,himm] at hd_a1;simp only [↓reduceIte] at hd_a1
     obtain ⟨hpc_alu,cyc,hcyc,halu⟩:=alu_dispatch_ok (uopBase u) hb24 op hbop
     rw [hpc_alu] at hd_pc
     have sta:=step_alu_op halu hd_pc;rw [hd_a0,hd_a1] at sta
     set ha:=(hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC PC_VM_WB
     obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
      step_vm_wb (h:=ha) hm rfl
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s0)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s1)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s2)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s4)
       (setReg_x10_setPC_getReg_eq _ _ _)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_t3) hd_mem
     exact ⟨hf',kd+2+kw,kd+(cyc+1)+kw,by om,by om,(std.trans sta).trans stw,hmf⟩
    case imm.imm v v0 =>
     cases op <;> simp at hm_match
     obtain ⟨⟨⟨⟨⟨⟨hv0,hb0⟩,hu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
     subst hv0
     obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
             _,hd_a0,hd_a1,hd_t3,_,hd_mem⟩ :=
      step_fetch_disp (rs1:=.x0) (rs2:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
     rw [hu,himm] at hd_a1;simp only [↓reduceIte] at hd_a1
     rw [getReg_x0_eq_zero] at hd_a0
     rw [hb0] at hd_pc
     have hd_pc':hd.pc=PV 113:=hd_pc.trans (by dc)
     have sta:=step_alu_op (op:=.add) (cyc:=1) (by dc) hd_pc'
     rw [hd_a0,hd_a1] at sta
     have hv_eq:BinOp.eval .add 0#64 v=BinOp.eval .add v 0#64:=by
      simp only [BinOp.eval,BitVec.zero_add,BVZ]
     rw [hv_eq] at sta
     set ha:=(hd.setReg .x10 (BinOp.eval .add v 0#64)).setPC PC_VM_WB
     obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
      step_vm_wb (h:=ha) hm rfl
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s0)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s1)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s2)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s4)
       (setReg_x10_setPC_getReg_eq _ _ _)
       ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_t3) hd_mem
     exact ⟨hf',kd+2+kw,kd+2+kw,by om,by om,(std.trans sta).trans stw,hmf⟩
   | load lk rd rs off =>
    simp only [uopMatchesMicro,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm_match
    obtain ⟨⟨⟨⟨⟨hblk,hnu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
    simp only [Micro.exec] at hm_exec
    split at hm_exec;case isFalse => cases hm_exec
    rename_i hv
    simp only [Option.some.injEq] at hm_exec;subst hm_exec
    have hsafe_a:SafeWord (g.getReg rs+off):=by
     cases i with
     | base j =>
      cases j <;> simp only [classify,Option.some.injEq,reduceCtorEq] at hcl
      all_goals
       (injection hcl with h1 h2 h3 h4
        cases h1;subst h2 h3 h4;simpa [SafeInstr,memAccess] using hsafe)
     | word _ _ _ _ => simp [classify] at hcl
     | sraiw _ _ _ => simp [classify] at hcl
    have hbrng:52 ≤ uopBase u /\ uopBase u < 80:=by
     unfold uopLoadKind at hblk;split at hblk <;> simp_all
    obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
            hd_t2,_,hd_a1,hd_t3,_,hd_mem⟩ :=
     step_fetch_disp (rs2:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
    obtain ⟨hpc_ld,hldok⟩:=load_dispatch_ok (uopBase u) hbrng.1 hbrng.2 lk hblk
    rw [hpc_ld] at hd_pc
    rw [himm] at hd_t2
    have hv_hd:accessValid (hd.getReg .x7) lk.width=true:=by rw [hd_t2];exact hv
    have hd_zero:hd.getReg .x11=0#64 :=
     kg_load_rhs_zero (h:=hd) (g:=g) (u:=u) hnu hd_a1
    have stl:=step_load_op hldok hd_pc hv_hd hd_zero
    have hread_eq:lk.read hd (hd.getReg .x7)=lk.read g (g.getReg rs+off):=by
     rw [hd_t2]
     have heq1:lk.read hd (g.getReg rs+off)=lk.read h (g.getReg rs+off):=by
      cases lk <;> simp only [LoadKind.read,MachineState.getWord32,MachineState.getHalfword,MachineState.getByte,hd_mem]
     exact heq1.trans (hm.read_eq lk hsafe_a)
    rw [hread_eq] at stl
    set hl:=(hd.setReg .x10 (lk.read g (g.getReg rs+off))).setPC PC_VM_WB
    obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
     step_vm_wb (h:=hl) hm rfl
      ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s0)
      ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s1)
      ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s2)
      ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s4)
      (setReg_x10_setPC_getReg_eq _ _ _)
      ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_t3) hd_mem
    exact ⟨hf',kd+3+kw,kd+3+kw,by om,by om,(std.trans stl).trans stw,hmf⟩
   | store sk rs1 rs2 off =>
    simp only [uopMatchesMicro,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm_match
    obtain ⟨⟨⟨⟨⟨hbsk,hnu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
    simp only [Micro.exec] at hm_exec
    split at hm_exec;case isFalse => cases hm_exec
    rename_i hv
    simp only [Option.some.injEq] at hm_exec;subst hm_exec
    have hsafe_a:SafeWord (g.getReg rs1+off):=by
     cases i with
     | base j =>
      cases j <;> simp only [classify,Option.some.injEq,reduceCtorEq] at hcl
      all_goals
       (injection hcl with h1 h2 h3 h4
        cases h1;subst h2 h3 h4;simpa [SafeInstr,memAccess] using hsafe)
     | word _ _ _ _ => simp [classify] at hcl
     | sraiw _ _ _ => simp [classify] at hcl
    have hbrng:140 ≤ uopBase u /\ uopBase u < 148:=by
     unfold uopStoreKind at hbsk;split at hbsk <;> simp_all
    obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
            hd_t2,_,hd_a1,hd_t3,_,hd_mem⟩ :=
     step_fetch_disp (rd:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
    rw [hnu] at hd_a1;simp only [Bool.false_eq_true,↓reduceIte] at hd_a1
    rw [himm] at hd_t2
    obtain ⟨hdisp,ks,hks,hst_ok⟩:=store_dispatch_ok (uopBase u) hbrng.1 hbrng.2 sk hbsk
    have hd_pc':hd.pc=PV (106+uopBase u / 4):=hd_pc.trans hdisp
    have hv_hd:accessValid (hd.getReg .x7) sk.width=true:=by rw [hd_t2];exact hv
    obtain ⟨hf',st_s,hf_pc,hf_reg,hf_mem⟩:=hst_ok hd hd_pc' hv_hd hd_t3
    have hmem_write:∀ a:Word,hf'.getMem a=(sk.write hd (g.getReg rs1+off) (g.getReg rs2)).getMem a:=fun a => by
     rw [hf_mem a,hd_t2,hd_a1]
    have halign_d:sk=.d -> alignToDword (g.getReg rs1+off)=g.getReg rs1+off:=by
     intro hskd;subst hskd
     have hv8:accessValid (g.getReg rs1+off) 8=true:=hv
     unfold accessValid at hv8;simp only [Bool.and_eq_true] at hv8
     have hm8:(g.getReg rs1+off).toNat % 8=0:=by
      have:=hv8.2;simp only [decide_eq_true_eq] at this;exact this
     apply BVE;rw [alignToDword_toNat];om
    have hwrite_ne':∀ a:Word,a ≠ alignToDword (g.getReg rs1+off) ->
        hf'.getMem a=hd.getMem a:=fun a hne => by
     rw [hmem_write a]
     cases sk with
     | d =>
      simp only [StoreKind.write]
      have hne':a ≠ g.getReg rs1+off:=by rw [← halign_d rfl];exact hne
      exact setMem_getMem_ne hd _ hne'
     | w => simp only [StoreKind.write,MachineState.setWord32];exact setMem_getMem_ne hd _ hne
     | h => simp only [StoreKind.write,MachineState.setHalfword];exact setMem_getMem_ne hd _ hne
     | b => simp only [StoreKind.write,MachineState.setByte];exact setMem_getMem_ne hd _ hne
    have hwrite_eq:∀ a:Word,SafeWord a ->
        hf'.getMem a=(sk.write g (g.getReg rs1+off) (g.getReg rs2)).getMem a:=fun a hsa => by
     rw [hmem_write a]
     have haddr_mem:hd.getMem (alignToDword (g.getReg rs1+off))=g.getMem (alignToDword (g.getReg rs1+off)):=by
      rw [hd_mem];exact hm.memH _ (safeWord_alignToDword hsafe_a)
     have ha_mem:hd.getMem a=g.getMem a:=by rw [hd_mem];exact hm.memH a hsa
     cases sk with
     | d =>
      simp only [StoreKind.write]
      by_cases he:a=g.getReg rs1+off
      · subst he;simp only [setMem_getMem_self]
      · rw [setMem_getMem_ne _ _ he,setMem_getMem_ne _ _ he,ha_mem]
     | w =>
      simp only [StoreKind.write,MachineState.setWord32]
      by_cases he:a=alignToDword (g.getReg rs1+off)
      · subst he;simp only [setMem_getMem_self,haddr_mem]
      · rw [setMem_getMem_ne _ _ he,setMem_getMem_ne _ _ he,ha_mem]
     | h =>
      simp only [StoreKind.write,MachineState.setHalfword]
      by_cases he:a=alignToDword (g.getReg rs1+off)
      · subst he;simp only [setMem_getMem_self,haddr_mem]
      · rw [setMem_getMem_ne _ _ he,setMem_getMem_ne _ _ he,ha_mem]
     | b =>
      simp only [StoreKind.write,MachineState.setByte]
      by_cases he:a=alignToDword (g.getReg rs1+off)
      · subst he;simp only [setMem_getMem_self,haddr_mem]
      · rw [setMem_getMem_ne _ _ he,setMem_getMem_ne _ _ he,ha_mem]
    have hg_reg_sk:∀ r:Reg,(sk.write g (g.getReg rs1+off) (g.getReg rs2)).getReg r=g.getReg r:=by
     intro r;cases sk <;> simp [StoreKind.write,MachineState.setWord32,MachineState.setHalfword,MachineState.setByte,MachineState.setMem,MachineState.getReg]
    refine ⟨hf',kd+ks,kd+ks,by om,by om,std.trans st_s,?_⟩
    exact {
     pcH:=hf_pc
     s0H:=(hf_reg .x8 (by dc)).trans hd_s0
     s1H:=(hf_reg .x9 (by dc)).trans hd_s1
     s2H:=(hf_reg .x18 (by dc)).trans hd_s2
     s4H:=(hf_reg .x21 (by dc)).trans hd_s4
     uopsH:=fun idx' hi' => by
      have hi1210:idx' < 1210:=by have hlen:s54KgUops64.length=1210:=(by decide +kernel);om
      rw [hwrite_ne' _ (safe_align_ne_uop _ hsafe_a idx' hi1210),hd_mem];exact hm.uopsH idx' hi'
     regsH:=fun r => by
      rw [hwrite_ne' _ (reg_align_ne_safe _ (safeWord_alignToDword hsafe_a) r).symm,
       hd_mem,MGR,hg_reg_sk];exact hm.regsH r
     memH:=fun a ha => (hwrite_eq a ha).trans (MGM).symm }
   | branch op rs1 rs2 off =>
    simp only [uopMatchesMicro,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm_match
    obtain ⟨⟨⟨⟨⟨hbop,hnu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
    simp only [Micro.exec,Option.some.injEq] at hm_exec;subst hm_exec
    have hbrng:36 ≤ uopBase u /\ uopBase u < 96:=by
     unfold uopCmpOp at hbop;split at hbop <;> simp_all
    obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
            _,hd_a0,hd_a1,hd_t3,hd_t6,hd_mem⟩ :=
     step_fetch_disp (rd:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
    rw [hnu] at hd_a1;simp only [Bool.false_eq_true,↓reduceIte] at hd_a1
    obtain ⟨hpc_br,hbrok⟩:=branch_dispatch_ok (uopBase u) hbrng.1 hbrng.2 op hbop
    rw [hpc_br] at hd_pc
    obtain ⟨nb,tmp,hnb,stb⟩:=hbrok hd hd_pc
    rw [hd_a0,hd_a1] at stb
    by_cases hcond:op.eval (g.getReg rs1) (g.getReg rs2)=true
    · rw [if_pos hcond] at stb ⊢
      obtain ⟨hf',stt,hmf⟩ :=
       step_vm_br_taken (h:=hd.setPC PC_VM_BR_TAKEN) hm rfl
        hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
      rw [himm] at hmf
      exact ⟨hf',kd+nb+2,kd+nb+2,by om,by om,(std.trans stb).trans stt,hmf⟩
    · rw [if_neg hcond] at stb ⊢
      set ha:=(hd.setReg .x10 tmp).setPC PC_VM_WB
      obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
       step_vm_wb (rd:=.x0) (h:=ha) hm rfl
        ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s0)
        ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s1)
        ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s2)
        ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_s4)
        (setReg_x10_setPC_getReg_eq _ _ _)
        ((setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans hd_t3) hd_mem
      exact ⟨hf',kd+nb+kw,kd+nb+kw,by om,by om,(std.trans stb).trans stw,hmf⟩
   | jal rd off =>
    simp only [uopMatchesMicro,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm_match
    obtain ⟨⟨⟨⟨hnu,hrd⟩,hrs1⟩,hrs2⟩,hjmp⟩:=hm_match
    simp only [Micro.exec,Option.some.injEq] at hm_exec;subst hm_exec
    obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
            _,_,_,hd_t3,hd_t6,hd_mem⟩ :=
     step_fetch_disp (rs1:=.x0) (rs2:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
    rcases hjmp with ⟨⟨hb8,hr0⟩,hrel⟩ | ⟨hb48,himm⟩
    · subst rd
      rw [hb8] at hd_pc
      have hbt:hd.pc=PC_VM_BR_TAKEN:=hd_pc.trans (by dc)
      obtain ⟨hf',stt,hmf⟩:=step_vm_br_taken (h:=hd) hm hbt hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
      rw [hrel] at hmf
      exact ⟨hf',kd+2,kd+2,by om,by om,std.trans stt,hmf⟩
    rw [hb48] at hd_pc
    have hd_pc':hd.pc=PV 106:=hd_pc.trans (by dc)
    have stj:=vmBlk b_h_jal (by dc) hd hd_pc' trivial
    set hj:=b_h_jal.res.toState hd
    have hj_s2:hj.getReg .x18=g.pc+off:=by
     have hidxpc:guestPC idx=g.pc:=by
      unfold guestPC
      apply BVE
      rw [BVO,NML (by have:=g.pc.isLt;unfold idx;om)]
      unfold idx
      om
     change hd.getReg .x31+jumpOrigin=g.pc+off
     rw [hd_t6,BitVec.add_comm (uopImm u) jumpOrigin,himm,hidxpc]
    obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
     step_vm_wb (h:=hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t3 hd_mem
    exact ⟨hf',kd+3+kw,kd+3+kw,by om,by om,(std.trans stj).trans stw,hmf⟩
   | jalr rd rs off =>
    simp only [uopMatchesMicro,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hm_match
    obtain ⟨⟨⟨⟨⟨⟨hr0,hb51⟩,hnu⟩,hrd⟩,hrs1⟩,hrs2⟩,himm⟩:=hm_match
    subst rd
    simp only [Micro.exec,Option.some.injEq] at hm_exec;subst hm_exec
    obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
            hd_t2,_,_,hd_t3,_,hd_mem⟩ :=
     step_fetch_disp (rs2:=.x0) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
    rw [hb51] at hd_pc
    have hd_pc':hd.pc=PV 145:=hd_pc.trans (by dc)
    have stj:=vmBlk b_h_jalr (by dc) hd hd_pc' trivial
    set hj:=b_h_jalr.res.toState hd
    have hj_s2:hj.getReg .x18=(g.getReg rs+off) &&& ~~~1#64:=by
     change hd.getReg .x7 &&& 0xfffffffffffffffe#64=_
     rw [hd_t2,himm];rfl
    obtain ⟨hf',kw,hkw,stw,hmf⟩ :=
     step_vm_wb (rd:=.x0) (h:=hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 rfl hd_t3 hd_mem
    exact ⟨hf',kd+3+kw,kd+6+kw,by om,by om,(std.trans stj).trans stw,hmf⟩
theorem emu_ecall_pre {h g:MachineState}
    (hm:HostMatches s54KgUops64 h g)
    (hf:fetch allocatedImage g=some (.base .ECALL)) :
    ∃ h' k,k ≤ 20 /\ Steps emuKeygenImage h k k h' /\
     fetch emuKeygenImage h'=some (.base .ECALL) /\
     h'.pc=PV 134 /\
     h'.getReg .x8 =0xf7e000#64 /\
     h'.getReg .x9 =VM_REGS /\
     h'.getReg .x18=g.pc+4#64 /\
     h'.getReg .x21=PC_DECODE_LINK /\
     h'.getReg .x28=0#64 /\
     h'.getReg .x5 =g.getReg .x5 /\
     h'.getReg .x10=g.getReg .x10 /\
     h'.getReg .x11=g.getReg .x11 /\
     h'.getReg .x12=g.getReg .x12 /\
     (∀ a,h'.getMem a=h.getMem a):=by
 unfold fetch at hf
 by_cases hgpc:0x1000 ≤ g.pc.toNat /\ g.pc.toNat % 4=0
 case neg => simp [hgpc] at hf
 simp only [hgpc,and_self,↓reduceIte] at hf
 set idx:=(g.pc.toNat - 0x1000) / 4
 cases hget:allocatedImage.code[idx]? with
 | none => rw [hget] at hf;cases hf
 | some w =>
  rw [hget] at hf
  have hidx:idx < allocatedCode.length:=(List.getElem?_eq_some_iff.mp hget).1
  have hw_eq:allocatedCode[idx]'hidx=w:=(List.getElem?_eq_some_iff.mp hget).2
  have hok:=kgUops_ok_get idx hidx
  rw [hw_eq] at hok
  set u:=s54KgUops64[idx]'(by rw [kgUops_len];exact hidx)
  have hu_at:u=s54KgUops64[idx]'(by rw [kgUops_len];exact hidx):=rfl
  dsimp only at hf
  unfold uopOk at hok
  rw [hf] at hok
  simp only [Bool.and_eq_true,beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hop,hrd⟩,hrs1⟩,hrs2⟩,_⟩:=hok
  have hbase:uopBase u=104:=by unfold uopBase;rw [hop]
  obtain ⟨hd,kd,hkd,std,hd_pc,hd_s0,hd_s1,hd_s2,hd_s4,
          _,hd_a0,hd_a1,hd_t3,_,hd_mem⟩ :=
   step_fetch_disp (rd:=.x0) (rs1:=.x10) (rs2:=.x11) hm ⟨hgpc.1,hgpc.2,rfl⟩ hidx hu_at hrd hrs1 hrs2
  have him:uopUseImm u=false:=by unfold uopUseImm;rw [hop];dc
  rw [him] at hd_a1
  simp only [Bool.false_eq_true,↓reduceIte] at hd_a1
  rw [hbase] at hd_pc
  have hd_pc':hd.pc=PV 132:=hd_pc.trans (by dc)
  have hobl:b_h_ecall_ld.res.obligs hd:=by
   simp only [Result.obligs,b_h_ecall_ld.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hd_s1]
   exact ⟨reg_ptr_valid .x12,reg_ptr_valid .x5⟩
  have ste:=vmBlk b_h_ecall_ld (by dc) hd hd_pc' hobl
  set he:=b_h_ecall_ld.res.toState hd
  have hfe:fetch emuKeygenImage he=some (.base .ECALL):=by
   rw [vm_fetch_word 134 0x73#32 (by dc) he rfl];rfl
  refine ⟨he,kd+2,by om,std.trans ste,hfe,rfl,
   hd_s0,hd_s1,hd_s2,hd_s4,hd_t3,?_,?_,?_,?_,hd_mem⟩
  · change hd.getMem (hd.getReg .x9+192#64)=_;rw [hd_s1,hd_mem];exact hm.regsH .x5
  · exact hd_a0
  · exact hd_a1
  · change hd.getMem (hd.getReg .x9+232#64)=_;rw [hd_s1,hd_mem];exact hm.regsH .x12
theorem emu_hash_post {h h0 g:MachineState} (ans:BitVec 256)
    (hm:HostMatches s54KgUops64 h0 g)
    (hpc:h.pc=PV 134)
    (hs0:h.getReg .x8 =0xf7e000#64)
    (hs1:h.getReg .x9 =VM_REGS)
    (hs2:h.getReg .x18=g.pc+4#64)
    (hs4:h.getReg .x21=PC_DECODE_LINK)
    (ht3:h.getReg .x28=0#64)
    (h12:h.getReg .x12=g.getReg .x12)
    (hmem:∀ a,h.getMem a=h0.getMem a)
    (hv:hashArgumentsValid g=true)
    (hsafe:SafeHash g) :
    ∃ h',Steps emuKeygenImage (writeHash h ans) 3 6 h' /\
     HostMatches s54KgUops64 h' (writeHash g ans):=by
 have hpc':(writeHash h ans).pc=PV 135:=by
  change h.pc+4#64=PV 135;rw [hpc];dc
 have st_mul:=step_alu_op (op:=.mulhu) (k:=135) (cyc:=4) (by dc) hpc'
 set h1:=((writeHash h ans).setReg .x10
  (BinOp.eval .mulhu ((writeHash h ans).getReg .x10) ((writeHash h ans).getReg .x11))).setPC PC_VM_WB
 have h1_t3:h1.getReg .x28=0#64 :=
  (setReg_x10_setPC_getReg_ne _ _ _ (by dc)).trans (by rw [writeHash_getReg];exact ht3)
 have st_wb:=vmBlk b_wb_chk (by dc) h1 rfl trivial
 set h':=b_wb_chk.res.toState h1
 have h'_pc:h'.pc=PC_VM_FETCH:=by
  simp only [h',Result.toState_pc,b_wb_chk.res,E.eval,CmpOp.eval,h1_t3];dc
 have h'_reg:∀ r:Reg,r ≠ .x10 -> h'.getReg r=h.getReg r:=by
  intro r hr
  have hr1:h'.getReg r=h1.getReg r:=by cases r <;> rfl
  exact hr1.trans ((setReg_x10_setPC_getReg_ne _ _ _ hr).trans (writeHash_getReg h ans r))
 have stj:Steps emuKeygenImage (writeHash h ans) 3 6 h' :=
  Steps.of_eq (st_mul.trans st_wb) (by dsimp only [b_wb_chk.res]) (by dsimp only [b_wb_chk.res])
 have hdst_rng:(g.getReg .x12).toNat+32 ≤ MEMORY_BYTES:=by
  unfold hashArgumentsValid rangeValid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  exact hv.2
 have hdst_safe:∀ j < 4,SafeWord (g.getReg .x12+W64 (8*j)):=by
  intro j hj
  unfold SafeWord
  have hadd:(g.getReg .x12+W64 (8*j)).toNat=(g.getReg .x12).toNat+8*j:=by
   simp only [BVA,BVO]
   simp only [MEMORY_BYTES] at hdst_rng;om
  rw [hadd]
  rcases hsafe.2 with hlo | hhi
  · left;om
  · right;om
 have hwrite_ne:∀ a:Word,(∀ j < 4,a ≠ g.getReg .x12+W64 (8*j)) ->
     (writeHash h ans).getMem a=h0.getMem a:=by
  intro a hne
  unfold writeHash
  rw [MGM,h12]
  have hstep:∀ (s:MachineState) (base:Word) (ws:List Word),
      (∀ j < ws.length,a ≠ base+W64 (8*j)) ->
      (s.writeWords base ws).getMem a=s.getMem a:=by
   intro s base ws
   induction ws generalizing s base with
   | nil => intro _;rfl
   | cons w ws ih =>
    intro hne'
    simp only [MachineState.writeWords]
    rw [ih _ _ (fun j hj => by
     have:=hne' (j+1) (by simp;om)
     have heq:base+8+W64 (8*j)=base+W64 (8*(j+1)):=by
      apply BVE;simp [BVA,BVO];om
     rw [heq];exact this)]
    exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
  rw [hstep h (g.getReg .x12) _ (by simpa using hne),hmem a]
 have hwrite_eq:∀ a:Word,SafeWord a -> (writeHash h ans).getMem a=(writeHash g ans).getMem a:=by
  intro a ha
  unfold writeHash
  rw [MGM,MGM,h12]
  have hgo:∀ (s1 s2:MachineState) (base:Word) (ws:List Word),
      s1.getMem a=s2.getMem a ->
      (s1.writeWords base ws).getMem a=(s2.writeWords base ws).getMem a:=by
   intro s1 s2 base ws
   induction ws generalizing s1 s2 base with
   | nil => intro heq;exact heq
   | cons w ws ih =>
    intro heq
    simp only [MachineState.writeWords]
    apply ih
    by_cases hhit:a=base
    · subst hhit;simp [MachineState.setMem,MachineState.getMem]
    · rw [setMem_getMem_ne _ _ hhit,setMem_getMem_ne _ _ hhit,heq]
  exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
 have h'_mem1:∀ a,h'.getMem a=h1.getMem a:=fun _ => rfl
 have h'_mem:∀ a,h'.getMem a=(writeHash h ans).getMem a:=fun a =>
  (h'_mem1 a).trans (setReg_setPC_getMem _ _ _ _ a)
 refine ⟨h',stj,?_⟩
 exact {
  pcH:=h'_pc
  s0H:=(h'_reg .x8 (by dc)).trans hs0
  s1H:=(h'_reg .x9 (by dc)).trans hs1
  s2H:=(h'_reg .x18 (by dc)).trans hs2
  s4H:=(h'_reg .x21 (by dc)).trans hs4
  uopsH:=fun idx hi => by
   have hi1210:idx < 1210:=by have hlen:s54KgUops64.length=1210:=(by decide +kernel);om
   rw [h'_mem,hwrite_ne _ (fun j hj heq =>
    safe_align_ne_uop _ (hdst_safe j hj) idx hi1210 (by rw [← uop_ptr_align idx hi1210];exact congrArg alignToDword heq))]
   exact hm.uopsH idx hi
  regsH:=fun r => by
   rw [h'_mem,hwrite_ne _ (fun j hj heq =>
    reg_align_ne_safe _ (hdst_safe j hj) r heq.symm),writeHash_getReg]
   exact hm.regsH r
  memH:=fun a ha => (h'_mem a).trans (hwrite_eq a ha) }
theorem emu_hash_input_eq {h h0 g:MachineState}
    (hm:HostMatches s54KgUops64 h0 g)
    (h10:h.getReg .x10=g.getReg .x10)
    (h11:h.getReg .x11=g.getReg .x11)
    (h12:h.getReg .x12=g.getReg .x12)
    (hmem:∀ a,h.getMem a=h0.getMem a)
    (hv:hashArgumentsValid g=true)
    (hsafe:SafeHash g) :
    hashArgumentsValid h=true /\ hashInput h=hashInput g:=by
 have hv_h:hashArgumentsValid h=true:=by
  unfold hashArgumentsValid at hv ⊢;rw [h10,h11,h12];exact hv
 refine ⟨hv_h,?_⟩
 have hrng:(g.getReg .x10).toNat+(g.getReg .x11).toNat ≤ MEMORY_BYTES:=by
  unfold hashArgumentsValid rangeValid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  exact hv.1.1.2
 have hdiv:64*((g.getReg .x11).toNat / 64 - 1+1)=(g.getReg .x11).toNat:=by
  unfold hashArgumentsValid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  om
 have hrb:readBuffer h (g.getReg .x10).toNat (64*((g.getReg .x11).toNat / 64 - 1+1)) =
     readBuffer g (g.getReg .x10).toNat (64*((g.getReg .x11).toNat / 64 - 1+1)):=by
  have h1:readBuffer h (g.getReg .x10).toNat (64*((g.getReg .x11).toNat / 64 - 1+1)) =
      readBuffer h0 (g.getReg .x10).toNat (64*((g.getReg .x11).toNat / 64 - 1+1)):=by
   unfold readBuffer;congr 1;apply Finset.sum_congr rfl
   intro i _;simp only [MachineState.getByte,hmem]
  rw [h1]
  apply hm.readBuffer_eq
  rw [hdiv]
  rcases hsafe.1 with h1 | h2
  · exact .inl h1
  · exact .inr ⟨h2,by simp only [MEMORY_BYTES] at hrng;omega⟩
 unfold hashInput;dsimp only
 have h10n:(h.getReg .x10).toNat=(g.getReg .x10).toNat:=congrArg BitVec.toNat h10
 have h11n:(h.getReg .x11).toNat=(g.getReg .x11).toNat:=congrArg BitVec.toNat h11
 generalize (h.getReg .x10).toNat=a10 at h10n ⊢
 generalize (h.getReg .x11).toNat=a11 at h11n ⊢
 subst h10n h11n
 exact congrArg (fun b => (⟨(g.getReg .x11).toNat / 64 - 1,b⟩:Query)) hrb
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
end
section
set_option Elab.async false
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
private theorem vmKgData_len:vmKgData.length=2080:=emuKeygen_dataLen
def emuKgInit (sk:SecretKey):MachineState :=
 ((initialMachine.writeBytesAsWords (W64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).setReg .x2 (W64 (dataBase emuKeygenImage))
shrincs_block b_boot_init   :=symRun {} ((vmKgCode.drop 0).take 3)    (PV 0)   15
shrincs_block b_bl_chk      :=symRun {} ((vmKgCode.drop 3).take 1)    (PV 3)   10
shrincs_block b_bl_tag      :=symRun {} ((vmKgCode.drop 4).take 2)    (PV 4)   10
shrincs_block b_bl_lz_chk   :=symRun {} ((vmKgCode.drop 7).take 1)   (PV 7)  10
shrincs_block b_lz_dist_call:=symRun {} ((vmKgCode.drop 8).take 2)   (PV 8)  10
shrincs_block b_lz_ptr_bias :=symRun {} ((vmKgCode.drop 10).take 7)  (PV 10)  20
shrincs_block b_lz_cp       :=symRun {} ((vmKgCode.drop 17).take 7)   (PV 17)  15
shrincs_block b_lz_end      :=symRun {} ((vmKgCode.drop 24).take 1)   (PV 24)  10
shrincs_block b_link        :=symRun {} ((vmKgCode.drop 53).take 1)   (PV 53) 10
shrincs_block b_lit_op      :=symRun {} ((vmKgCode.drop 25).take 3)   (PV 25)  10
shrincs_block b_lit_rd_call :=symRun {} ((vmKgCode.drop 28).take 1)   (PV 28)  10
shrincs_block b_lit_rd_st   :=symRun {} ((vmKgCode.drop 29).take 3)   (PV 29)  10
shrincs_block b_lit_skip:=symRun {} ((vmKgCode.drop 30).take 2) (PV 30) 10
shrincs_block b_lit_rs1_b1  :=symRun {} ((vmKgCode.drop 32).take 1)   (PV 32)  10
shrincs_block b_lit_rs1_call:=symRun {} ((vmKgCode.drop 33).take 1)   (PV 33)  10
shrincs_block b_lit_rs1_st  :=symRun {} ((vmKgCode.drop 34).take 1)   (PV 34)  10
shrincs_block b_lit_rs2_chk :=symRun {} ((vmKgCode.drop 35).take 2)   (PV 35)  10
shrincs_block b_lit_rs2_call:=symRun {} ((vmKgCode.drop 37).take 1)   (PV 37)  10
shrincs_block b_lit_rs2_st  :=symRun {} ((vmKgCode.drop 38).take 1)   (PV 38)  10
shrincs_block b_lit_imm_chk0:=symRun {} ((vmKgCode.drop 39).take 2)   (PV 39)  10
shrincs_block b_lit_imm_call:=symRun {} ((vmKgCode.drop 41).take 2)   (PV 41)  10
shrincs_block b_lit_imm_chk :=symRun {} ((vmKgCode.drop 43).take 1)   (PV 43)  10
shrincs_block b_lit_imm_rb  :=symRun {} ((vmKgCode.drop 44).take 2)   (PV 44)  10
shrincs_block b_lit_imm_sext:=symRun {} ((vmKgCode.drop 46).take 2)   (PV 46)  10
shrincs_block b_lit_scale   :=symRun {} ((vmKgCode.drop 48).take 3)   (PV 48)  15
shrincs_block b_lit_imm_st  :=symRun {} ((vmKgCode.drop 51).take 1)   (PV 51)  10
shrincs_block b_lit_next    :=symRun {} ((vmKgCode.drop 52).take 2)   (PV 52)  10
shrincs_block b_rbit_chk    :=symRun {} ((vmKgCode.drop 54).take 1)   (PV 54)  10
shrincs_block b_rbit_refill :=symRun {} ((vmKgCode.drop 56).take 2)   (PV 56)  10
shrincs_block b_rbit_ok     :=symRun {} ((vmKgCode.drop 58).take 6)   (PV 58)  12
shrincs_block b_rb_init     :=symRun {} ((vmKgCode.drop 64).take 1)   (PV 64)  10
shrincs_block b_rb_call     :=symRun {} ((vmKgCode.drop 65).take 1)   (PV 65)  10
shrincs_block b_rb_step     :=symRun {} ((vmKgCode.drop 66).take 2)   (PV 66)  10
shrincs_block b_rb_ret      :=symRun {} ((vmKgCode.drop 68).take 1)   (PV 68)  10
shrincs_block b_huff_reg    :=symRun {} ((vmKgCode.drop 69).take 1)   (PV 69)  10
shrincs_block b_hd_init     :=symRun {} ((vmKgCode.drop 70).take 2)   (PV 70)  10
shrincs_block b_hd_call     :=symRun {} ((vmKgCode.drop 72).take 1)   (PV 72)  10
shrincs_block b_hd_cmp      :=symRun {} ((vmKgCode.drop 74).take 4)   (PV 74)  10
shrincs_block b_hd_hit      :=symRun {} ((vmKgCode.drop 78).take 1)   (PV 78)  10
shrincs_block b_hd_ret      :=symRun {} ((vmKgCode.drop 80).take 2)   (PV 80)  10
shrincs_block b_boot_done   :=symRun {} ((vmKgCode.drop 82).take 2)   (PV 82)  15
shrincs_block b_zero_blob   :=symRun {} ((vmKgCode.drop 84).take 3)   (PV 84)  10
shrincs_block b_boot_fin    :=symRun {} ((vmKgCode.drop 87).take 1)  (PV 87) 10
theorem Steps_of_lbu {image:Image} {s:MachineState} {rd rs1:Reg} {off:BitVec 12}
    (hf:fetch image s=some (.base (.LBU rd rs1 off)))
    (hv:accessValid (s.getReg rs1+signExtend12 off) 1=true) :
    Steps image s 1 1
     ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
 have hs:ordinaryStep s (.base (.LBU rd rs1 off)) =
     some ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
  rw [classify_sound (m:=.load .bu rd rs1 (signExtend12 off)) rfl s]
  simp [Micro.exec,hv,LoadKind.read,LoadKind.width]
 exact Steps.step hf hs (Steps.refl _)
theorem Steps.of_lb {image:Image} {s:MachineState} {rd rs1:Reg} {off:BitVec 12}
    (hf:fetch image s=some (.base (.LB rd rs1 off)))
    (hv:accessValid (s.getReg rs1+signExtend12 off) 1=true) :
    Steps image s 1 1
     ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).signExtend 64)).setPC (s.pc+4#64)):=by
 have hs:ordinaryStep s (.base (.LB rd rs1 off)) =
     some ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).signExtend 64)).setPC (s.pc+4#64)):=by
  rw [classify_sound (m:=.load .b rd rs1 (signExtend12 off)) rfl s]
  simp [Micro.exec,hv,LoadKind.read,LoadKind.width]
 exact Steps.step hf hs (Steps.refl _)
private theorem signExtend_byte_bge_zero (b:Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64)=decide ((b.toNat &&& 128)=0):=by
 revert b;dc
private theorem signExtend_byte_bge_zero_lt128 (b:Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64)=decide (b.toNat < 128):=by
 revert b;dc
private theorem signExtend_byte_width (b:Byte) (h:128 ≤ b.toNat) :
    0#64 - b.signExtend 64=W64 (256 - b.toNat) /\
    b.signExtend 64=0#64 - W64 (256 - b.toNat):=by
 revert b h;dc
private theorem signExtend_byte_and_15 (b:Byte) :
    (b.signExtend 64 &&& 15#64)=W64 (b.toNat &&& 15):=by
 revert b;dc
private theorem signExtend_byte_eq_ofNat (b:Byte) (h:(b.toNat &&& 128)=0) :
    b.signExtend 64=W64 b.toNat:=by
 revert b h;dc
private theorem imm_scale_shift_eq (b:Byte) :
    ((0x2030c000#64 >>> ((W64 (b.toNat &&& 28)).toNat % 64)).toNat % 64) =
     immShiftAmt b.toNat:=by
 revert b;dc
private theorem byte_and_14 (b:Byte) :
    (W64 b.toNat &&& 28#64)=W64 (b.toNat &&& 28):=by
 revert b;dc
private theorem byte_flag_14_eq0 (b:Byte) :
    ((W64 b.toNat &&& 28#64) == 0#64)=decide (b.toNat &&& 28=0):=by
 revert b;dc
private theorem sub_zero_neg_mod64 (w:Nat) (hw:0 < w) (hw2:w < 21) :
    ((0#64 - W64 w).toNat % 64)=(64 - w) % 64:=by
 interval_cases w <;> dc
theorem blob_addr_valid (k:Nat) (hk:k < vmKgData.length) :
    accessValid (W64 (VM_DATA_BASE+k)) 1=true:=by
 rw [vmKgData_len] at hk
 apply accessValid_of_nat _ 1
 · simp only [BVO,VM_DATA_BASE,MEMORY_BYTES];om
 · simp only [BVO];om
private theorem replaceByte_zero_noop (w:Word) (bo:Nat) (hbo:bo < 8)
    (hz:extractByte w bo=0#8) :
    replaceByte w bo ((W64 0).truncate 8)=w:=by
 have h255:∀ k < 64,Nat.testBit 255 k=decide (k < 8):=by decide +kernel
 unfold replaceByte
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat,hi,decide_true,
  Bool.true_and,Nat.zero_testBit,Bool.and_false,Bool.or_false]
 by_cases h:bo*8 ≤ i /\ i < bo*8+8
 · have hlt:i - bo*8 < 8:=by om
   have hbit:=congrArg (fun x:BitVec 8 => x.getLsbD (i - bo*8)) hz
   simp only [extractByte,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ofNat,hlt,decide_true,Bool.true_and,
    Nat.zero_testBit] at hbit
   have hidx:bo*8+(i - bo*8)=i:=by om
   rw [hidx] at hbit
   simp [hbit]
 · by_cases hge:bo*8 ≤ i
   · have hnot:¬ (i < bo*8):=by om
     have hge8:¬ (i - bo*8 < 8):=by om
     have hlt64:i - bo*8 < 64:=by om
     simp [hnot,hlt64,h255 (i - bo*8) hlt64,hge8]
   · have hlt:i < bo*8:=by om
     simp [hlt]
private theorem replaceWord32_1_zero_noop (w:Word) (hz:extractWord32 w 1=0#32) :
    replaceWord32 w 1 ((0#64:Word).truncate 32)=w:=by
 unfold replaceWord32
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat,hi,decide_true,
  Bool.true_and,Nat.zero_testBit,Bool.and_false,Bool.or_false,Nat.one_mul]
 by_cases hge:32 ≤ i
 · have hlt:i - 32 < 32:=by om
   have hbit:=congrArg (fun x:BitVec 32 => x.getLsbD (i - 32)) hz
   simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ofNat,hlt,decide_true,Bool.true_and,
    Nat.zero_testBit,Nat.mul_one] at hbit
   have hidx:32+(i - 32)=i:=by om
   rw [hidx] at hbit
   simp [hbit]
 · have hlt:i < 32:=by om
   simp [hlt]
private theorem extractByte_replaceByte_ne (w:Word) (bo1 bo2:Nat) (b:BitVec 8)
    (hne:bo1 ≠ bo2) (h1:bo1 < 8) (h2:bo2 < 8) :
    extractByte (replaceByte w bo1 b) bo2=extractByte w bo2:=by
 have h255:∀ k < 64,Nat.testBit 255 k=decide (k < 8):=by decide +kernel
 unfold extractByte replaceByte
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and]
 have hlt64:bo2*8+i < 64:=by om
 simp only [hlt64,decide_true,Bool.true_and]
 by_cases hge:bo1*8 ≤ bo2*8+i
 · have hnot:¬ (bo2*8+i < bo1*8):=by om
   have hge8:¬ (bo2*8+i - bo1*8 < 8):=by om
   have hlt64':bo2*8+i - bo1*8 < 64:=by om
   have hb0:b.getLsbD (bo2*8+i - bo1*8)=false:=by
    simp [BitVec.getLsbD,Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide:0 < 2) (by om:8 ≤ bo2*8+i - bo1*8)))]
   simp [hnot,hlt64',h255 (bo2*8+i - bo1*8) hlt64',hge8,hb0]
 · have hlt:bo2*8+i < bo1*8:=by om
   simp [hlt]
private theorem extractWord32_1_replaceByte_lo (w:Word) (bo:Nat) (b:BitVec 8) (hbo:bo < 4) :
    extractWord32 (replaceByte w bo b) 1=extractWord32 w 1:=by
 have h255:∀ k < 64,Nat.testBit 255 k=decide (k < 8):=by decide +kernel
 unfold extractWord32 replaceByte
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.getLsbD_ofNat,hi,decide_true,Bool.true_and,Nat.one_mul,Nat.mul_one]
 have hlt64:32+i < 64:=by om
 have hnot:¬ (32+i < bo*8):=by om
 have hge8:¬ (32+i - bo*8 < 8):=by om
 have hlt64':32+i - bo*8 < 64:=by om
 have hb0:b.getLsbD (32+i - bo*8)=false:=by
  simp [BitVec.getLsbD,Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide:0 < 2) (by om:8 ≤ 32+i - bo*8)))]
 simp [hlt64,hnot,hlt64',h255 (32+i - bo*8) hlt64',hge8,hb0]
theorem replace_bytes_word_eq_packUop (w:Word) (op rd8 rs1_8 rs2_8:Nat)
    (h0:op < 256) (h1:rd8 < 256) (h2:rs1_8 < 256) (h3:rs2_8 < 256) (imm:Word) :
    replaceWord32
     (replaceByte
      (replaceByte
       (replaceByte
        (replaceByte w 0 ((W64 op).truncate 8))
        1 ((W64 rd8).truncate 8))
       2 ((W64 rs1_8).truncate 8))
      3 ((W64 rs2_8).truncate 8))
     1 (imm.truncate 32) =
    packUop op rd8 rs1_8 rs2_8 imm:=by
 have htr:∀ n < 256,((W64 n).truncate 8).zeroExtend 64=W64 n:=by
  intro n hn;apply BVE
  simp only [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BVO];om
 unfold replaceWord32 replaceByte packUop
 simp only [htr op h0,htr rd8 h1,htr rs1_8 h2,htr rs2_8 h3,
  NML h0,NML h1,NML h2,NML h3]
 have b_hi:∀ n < 256,∀ i,8 ≤ i -> Nat.testBit n i=false:=fun n hn i hi =>
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide:0 < 2) hi))
 have h255:∀ k < 64,Nat.testBit 255 k=decide (k < 8):=by decide +kernel
 have h32m:∀ k < 64,Nat.testBit 4294967295 k=decide (k < 32):=by decide +kernel
 apply BitVec.eq_of_getLsbD_eq;intro i hi
 simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat,hi,decide_true,
  Bool.true_and,Nat.zero_mul,Nat.one_mul,Nat.sub_zero,
  show 2*8=16 from rfl,show 3*8=24 from rfl]
 rw [h255 i hi,h255 (i - 8) (by om),h255 (i - 16) (by om),
     h255 (i - 24) (by om),h32m (i - 32) (by om)]
 by_cases h8:i < 8
 · simp [h8,show ¬(16 ≤ i) by om,show ¬(24 ≤ i) by om,show ¬(32 ≤ i) by om,
    show i - 8 < 64 by om,show i - 16 < 64 by om,show i - 24 < 64 by om,show i - 32 < 64 by om,
    show i < 16 by om,show i < 24 by om,show i < 32 by om]
 · by_cases h16:i < 16
   · simp [h8,h16,show i - 8 < 8 by om,show i - 8 < 64 by om,show i < 24 by om,show i < 32 by om,
      b_hi op h0 i (by om)]
   · by_cases h24:i < 24
     · simp [h8,h16,h24,show i - 16 < 8 by om,show i - 16 < 64 by om,show i < 32 by om,
        b_hi op h0 i (by om),b_hi rd8 h1 (i - 8) (by om)]
     · by_cases h32:i < 32
       · simp [h8,h16,h24,h32,show i - 24 < 8 by om,show i - 24 < 64 by om,
          b_hi op h0 i (by om),b_hi rd8 h1 (i - 8) (by om),b_hi rs1_8 h2 (i - 16) (by om)]
       · simp [h8,h16,h24,h32,show i - 32 < 32 by om,show i - 32 < 64 by om,
          b_hi op h0 i (by om),b_hi rd8 h1 (i - 8) (by om),b_hi rs1_8 h2 (i - 16) (by om),
          b_hi rs2_8 h3 (i - 24) (by om)]
private theorem bv_succ_add_neg1 (k:Nat) :
    W64 (k+1)+0xffffffffffffffff#64=W64 k:=by
 rw [show (0xffffffffffffffff#64:Word)=-1#64 from by dc,
     BitVec.ofNat_add,BitVec.add_assoc,
     show W64 1+(-1#64)=0#64 from by dc,BVZ]
private theorem bv_ofNat_bne_zero {k:Nat} (hk0:k ≠ 0) (hklt:k < 2 ^ 64) :
    (W64 k != 0#64)=true:=by
 rw [bne_iff_ne]
 intro heq
 have h:=congrArg BitVec.toNat heq
 rw [BVO,NML hklt] at h
 exact hk0 h
private theorem byte_and_1 :
    ∀ n < 256,(W64 n &&& 1#64)=W64 (n % 2):=by
 intro n hn
 apply BVE
 simp only [BitVec.toNat_and,BVO]
 rw [NML (by om:n < 2 ^ 64),show (1:Nat) % 2 ^ 64=1 from rfl,
     Nat.and_one_is_mod,NML (by om:n % 2 < 2 ^ 64)]
private theorem byte_flag_eq0 :
    ∀ n < 256,∀ mask ∈ [1,2,4,8,16,32,64,96,128],
     ((W64 n &&& W64 mask) == 0#64)=decide ((n &&& mask)=0):=by
 intro n hn mask hm
 have hmlt:mask < 256:=by simp at hm;om
 have hto:(W64 n &&& W64 mask).toNat=n &&& mask:=by
  simp only [BitVec.toNat_and,BVO]
  rw [NML (by om:n < 2 ^ 64),NML (by om:mask < 2 ^ 64)]
 by_cases h:(n &&& mask)=0
 · rw [decide_eq_true h,beq_iff_eq]
   apply BVE;rw [hto,h];rfl
 · rw [decide_eq_false h,beq_eq_false_iff_ne]
   intro heq;exact h (hto.symm.trans (congrArg BitVec.toNat heq))
private theorem append_bit_nat {acc bit:Nat} (hbit:bit < 2) (hacc:acc*2+bit < 2 ^ 64) :
    ((W64 acc <<< 1) ||| W64 bit)=W64 (acc*2+bit):=by
 apply BVE
 simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BVO,Nat.shiftLeft_eq]
 have hacc_mod:acc % 2 ^ 64*2 % 2 ^ 64=acc*2:=by om
 rw [hacc_mod,NML (by om:bit < 2 ^ 64)]
 have hbit_eq:bit=0 \/ bit=1:=by om
 rcases hbit_eq with rfl | rfl
 · simp only [Nat.or_zero,Nat.add_zero];om
 · have:(acc*2) ||| 1=acc*2+1:=by
    apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
     have h1s:Nat.testBit 1 (j+1)=false:=by
      simp [Nat.testBit,Nat.shiftRight_eq_div_pow]
      have:2 ^ (j+1) ≥ 2:=by
       have:=Nat.pow_le_pow_right (by decide:1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
       simpa using this
      rw [Nat.div_eq_of_lt (by om)]
     rw [h1s,Bool.or_false,Nat.testBit_succ,Nat.testBit_succ]
     rw [show (acc*2+1) / 2=acc by om,show (acc*2) / 2=acc by om]
   om
theorem uops_slot_ne_outside (idx:Nat) (hi:idx < N_UOPS) {a:Word}
    (ha:a.toNat < VM_LO \/ 0xf825d0 ≤ a.toNat) :
    a ≠ VM_UOPS+W64 (8*idx):=by
 intro h;subst h
 simp only [VM_UOPS,VM_LO,N_UOPS,BVA,BVO] at ha hi;om
theorem uops_slot_ne_blob (idx:Nat) (hi:idx < N_UOPS) (k:Nat) (hk:k < vmKgData.length) :
    alignToDword (W64 (VM_DATA_BASE+k)) ≠ VM_UOPS+W64 (8*idx):=by
 intro h
 have hlen:vmKgData.length=2080:=vmKgData_len
 have h1:=alignToDword_toNat (W64 (VM_DATA_BASE+k))
 have h2:=congrArg BitVec.toNat h
 simp only [VM_DATA_BASE,VM_UOPS,N_UOPS,BVA,BVO] at h1 h2 hi
 om
theorem uops_slot_ne_earlier (idx i:Nat) (hi:i < idx) (hlt:idx < N_UOPS) :
    VM_UOPS+W64 (8*i) ≠ VM_UOPS+W64 (8*idx):=by
 intro h
 have hto:=congrArg BitVec.toNat h
 simp only [VM_UOPS,N_UOPS,BVA,BVO] at hto hlt
 om
theorem uops_slot_ne_later (idx i:Nat) (hi:idx < i) (hlt:i < N_UOPS) :
    VM_UOPS+W64 (8*i) ≠ VM_UOPS+W64 (8*idx):=by
 intro h
 have hto:=congrArg BitVec.toNat h
 simp only [VM_UOPS,N_UOPS,BVA,BVO] at hto hlt
 om
def BlobAt (h:MachineState):Prop :=
 ∀ k (hk:k < vmKgData.length),h.getByte (W64 (VM_DATA_BASE+k))=vmKgData[k]'hk
theorem BlobAt.of_mem_eq {h h':MachineState} (hb:BlobAt h)
    (hm:∀ a,h'.getMem a=h.getMem a):BlobAt h':=by
 intro k hk;unfold MachineState.getByte;rw [hm];exact hb k hk
theorem BlobAt.of_set_uop {h h':MachineState} {idx:Nat} (hb:BlobAt h) (hi:idx < N_UOPS)
    (hm:∀ a,a ≠ VM_UOPS+W64 (8*idx) -> h'.getMem a=h.getMem a):BlobAt h':=by
 intro k hk
 unfold MachineState.getByte
 rw [hm _ (uops_slot_ne_blob idx hi k hk)]
 exact hb k hk
structure BitStAt (h:MachineState) (st:BitSt):Prop where
 posLe:st.pos ≤ vmKgData.length
 bsEq  : st.bytes=vmKgData.drop st.pos
 bufLt:st.buf < 256
 remLe:st.rem ≤ 8
 s2    : h.getReg .x18=W64 (VM_DATA_BASE+st.pos)
 s3    : h.getReg .x19=W64 st.buf
 s4    : h.getReg .x20=W64 st.rem
def RbitPreserved (h h':MachineState):Prop :=
 ∀ r:Reg,r ≠ .x5 -> r ≠ .x11 -> r ≠ .x18 -> r ≠ .x19 -> r ≠ .x20 -> h'.getReg r=h.getReg r
def BootRegsPreserved (h h':MachineState) (r:Reg):Prop :=
 h'.getReg .x2=h.getReg .x2 /\
 h'.getReg .x8=h.getReg .x8 /\
 h'.getReg .x9=h.getReg .x9 /\
 h'.getReg .x16=h.getReg .x16 /\
 h'.getReg .x24=h.getReg .x24 /\
 h'.getReg r=h.getReg r
theorem BootRegsPreserved.trans {a b c:MachineState} {r:Reg}
    (h1:BootRegsPreserved a b r) (h2:BootRegsPreserved b c r):BootRegsPreserved a c r :=
 ⟨h2.1.trans h1.1,h2.2.1.trans h1.2.1,h2.2.2.1.trans h1.2.2.1,
  h2.2.2.2.1.trans h1.2.2.2.1,h2.2.2.2.2.1.trans h1.2.2.2.2.1,
  h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
structure BootInv (h h0:MachineState) (acc:List Word) (st:BitSt):Prop where
 lenLe    : acc.length ≤ N_UOPS
 sp       : h.getReg .x2 =W64 VM_DATA_BASE
 s0       : h.getReg .x8 =VM_UOPS+W64 (8*acc.length)
 s1       : h.getReg .x9 =VM_UOPS+W64 (8*N_UOPS)
 bs       : BitStAt h st
 blob     : BlobAt h
 uops     : ∀ i (hi:i < acc.length),
  h.getMem (VM_UOPS+W64 (8*i))=acc.reverse[i]'(by rw [List.length_reverse];exact hi)
 zeroTail:∀ i,acc.length ≤ i -> i < N_UOPS ->
  h.getMem (VM_UOPS+W64 (8*i))=0#64
 outM     : ∀ a:Word,(a.toNat < VM_LO \/ 0xf825d0 ≤ a.toNat) -> h.getMem a=h0.getMem a
theorem step_read_bit {h:MachineState} {st st':BitSt} {bit:Nat} {retpc:Word}
    (hblob:BlobAt h) (hbs:BitStAt h st)
    (hcall:readBit st=some (bit,st'))
    (hpc:h.pc=PC_READ_BIT)
    (ht3:h.getReg .x28=retpc)
    (hret:(retpc &&& 0xfffffffffffffffe#64)=retpc) :
    ∃ h' k,k ≤ 10 /\ Steps emuKeygenImage h k k h' /\
     h'.pc=retpc /\
     h'.getReg .x5=W64 bit /\
     h'.getReg .x11=((h.getReg .x11 <<< 1) ||| W64 bit) /\
     bit < 2 /\
     BitStAt h' st' /\ RbitPreserved h h' /\ (∀ a,h'.getMem a=h.getMem a):=by
 have st_chk:=vmBlk b_rbit_chk (by dc) h hpc trivial
 set h1:=b_rbit_chk.res.toState h
 unfold readBit at hcall
 by_cases hrem0:st.rem=0
 · simp only [hrem0,↓reduceIte] at hcall
   cases hbytes:st.bytes with
   | nil => rw [hbytes] at hcall;cases hcall
   | cons b bs =>
    rw [hbytes] at hcall
    simp only [Option.some.injEq,Prod.mk.injEq] at hcall
    obtain ⟨rfl,rfl⟩:=hcall
    have hpos_lt:st.pos < vmKgData.length:=by
     have hlen:=congrArg List.length (hbs.bsEq.symm.trans hbytes)
     simp only [List.length_drop,List.length_cons] at hlen;om
    have hb_eq:b=vmKgData[st.pos]'hpos_lt:=by
     have h0:=congrArg (fun l => l[0]?) (hbs.bsEq.symm.trans hbytes)
     simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hpos_lt,
      List.getElem?_cons_zero,Option.some.injEq] at h0
     exact h0.symm
    have hbs_eq:bs=vmKgData.drop (st.pos+1):=by
     have htl:=congrArg List.tail (hbs.bsEq.symm.trans hbytes)
     simp only [List.tail_cons] at htl
     have hdrop:∀ (l:List Byte) (n:Nat),(l.drop n).tail=l.drop (n+1):=by
      intro l n;induction n generalizing l with
      | zero => cases l <;> rfl
      | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
     rw [hdrop] at htl;exact htl.symm
    have h1_pc:h1.pc=PV 55:=by
     simp only [h1,Result.toState_pc,b_rbit_chk.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [hbs.s4,hrem0];dc
    have hf_lbu:fetch emuKeygenImage h1=some (.base (.LBU .x19 .x18 0#12)):=by
     rw [vm_fetch_word 55 0x94983#32 (by dc) h1 h1_pc];rfl
    have h1_s2:h1.getReg .x18=W64 (VM_DATA_BASE+st.pos):=hbs.s2
    have hv_lbu:accessValid (h1.getReg .x18+signExtend12 0#12) 1=true:=by
     rw [h1_s2,show signExtend12 0#12=0#64 from rfl,BVZ]
     exact blob_addr_valid st.pos hpos_lt
    have st_lbu:=Steps_of_lbu hf_lbu hv_lbu
    set h2:=(h1.setReg .x19 ((h1.getByte (h1.getReg .x18+signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc+4#64)
    have h2_pc:h2.pc=PV 56:=by
     change h1.pc+4#64=PV 56;rw [h1_pc];dc
    have h2_s3:h2.getReg .x19=W64 b.toNat:=by
     have hg:h2.getReg .x19=(h1.getByte (h1.getReg .x18+signExtend12 0#12)).zeroExtend 64:=by
      simp [h2,MGR,MachineState.getReg_setReg_eq]
     rw [hg,h1_s2,show signExtend12 0#12=0#64 from rfl,BVZ]
     have hgetb:h1.getByte (W64 (VM_DATA_BASE+st.pos))=b:=by
      rw [hb_eq];exact (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) st.pos hpos_lt
     rw [hgetb];apply BVE
     simp [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    have st_ref:=vmBlk b_rbit_refill (by dc) h2 h2_pc trivial
    set h3:=b_rbit_refill.res.toState h2
    have h3_pc:h3.pc=PC_RBIT_OK:=rfl
    have st_ok:=vmBlk b_rbit_ok (by dc) h3 h3_pc trivial
    set h4:=b_rbit_ok.res.toState h3
    have hb_lt:b.toNat < 256:=b.isLt
    have h3_s2:h3.getReg .x18=W64 (VM_DATA_BASE+(st.pos+1)):=by
     change h2.getReg .x18+1#64=_
     have h2_s2:h2.getReg .x18=W64 (VM_DATA_BASE+st.pos):=by
      simpa [h2,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h1_s2
     rw [h2_s2];apply BVE
     simp only [BVA,BVO,VM_DATA_BASE]
     rw [vmKgData_len] at hpos_lt;om
    have h3_s3:h3.getReg .x19=W64 b.toNat:=h2_s3
    have h3_s4:h3.getReg .x20=8#64:=rfl
    have h3_t3:h3.getReg .x28=retpc:=by
     change h2.getReg .x28=retpc
     have h1_t3:h1.getReg .x28=retpc:=ht3
     simpa [h2,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h1_t3
    have h3_a1:h3.getReg .x11=h.getReg .x11:=by
     change h2.getReg .x11=h.getReg .x11
     have h1_a1:h1.getReg .x11=h.getReg .x11:=rfl
     simpa [h2,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h1_a1
    have hand1:(W64 b.toNat &&& 1#64)=W64 (b.toNat % 2) :=
     byte_and_1 b.toNat hb_lt
    have hshr1:(W64 b.toNat >>> ((1#64:Word).toNat % 64))=W64 (b.toNat / 2):=by
     have:((1#64:Word).toNat % 64)=1:=by dc
     rw [this];apply BVE
     simp only [BitVec.toNat_ushiftRight,BVO];om
    refine ⟨h4,10,by dc,
     Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
      (by dsimp only [b_rbit_chk.res,b_rbit_refill.res,b_rbit_ok.res])
      (by dsimp only [b_rbit_chk.res,b_rbit_refill.res,b_rbit_ok.res]),
     ?_,?_,?_,by om,
     { posLe:=by dsimp only;om,bsEq:=hbs_eq,bufLt:=by dsimp only;om,remLe:=by dsimp only;dc,
       s2:=h3_s2,
       s3:=by change (h3.getReg .x19 >>> ((1#64:Word).toNat % 64))=_;rw [h3_s3,hshr1],
       s4:=by change h3.getReg .x20+0xffffffffffffffff#64=7#64;rw [h3_s4];decide },
     fun r h5 h11 h18 h19 h20 => by
      cases r <;> first
       | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
       | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
     fun _ => rfl⟩
    · change (h3.getReg .x28 &&& 0xfffffffffffffffe#64)=retpc
      rw [h3_t3];exact hret
    · change (h3.getReg .x19 &&& 1#64)=W64 (b.toNat % 2)
      rw [h3_s3,hand1]
    · change ((h3.getReg .x11 <<< ((1#64:Word).toNat % 64)) ||| (h3.getReg .x19 &&& 1#64))=_
      rw [h3_a1,h3_s3,hand1];rfl
 · simp only [hrem0,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hcall
   obtain ⟨rfl,rfl⟩:=hcall
   have hrem_nz:(W64 st.rem != 0#64)=true :=
    bv_ofNat_bne_zero hrem0 (by have:=hbs.remLe;om)
   have h1_pc:h1.pc=PC_RBIT_OK:=by
    simp only [h1,Result.toState_pc,b_rbit_chk.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [hbs.s4,hrem_nz];dc
   have st_ok:=vmBlk b_rbit_ok (by dc) h1 h1_pc trivial
   set h4:=b_rbit_ok.res.toState h1
   have hand1:(W64 st.buf &&& 1#64)=W64 (st.buf % 2) :=
    byte_and_1 st.buf hbs.bufLt
   have hshr1:(W64 st.buf >>> ((1#64:Word).toNat % 64))=W64 (st.buf / 2):=by
    have:=hbs.bufLt;have:((1#64:Word).toNat % 64)=1:=by dc
    rw [this];apply BVE
    simp only [BitVec.toNat_ushiftRight,BVO];om
   have hsub1:W64 st.rem+0xffffffffffffffff#64=W64 (st.rem - 1):=by
    have:=hbs.remLe;interval_cases st.rem <;> first | exact absurd rfl hrem0 | dc
   refine ⟨h4,7,by dc,
    Steps.of_eq (st_chk.trans st_ok)
     (by dsimp only [b_rbit_chk.res,b_rbit_ok.res])
     (by dsimp only [b_rbit_chk.res,b_rbit_ok.res]),
    ?_,?_,?_,by om,
    { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=by dsimp only;have:=hbs.bufLt;om,
      remLe:=by dsimp only;have:=hbs.remLe;om,
      s2:=hbs.s2,
      s3:=by change (h.getReg .x19 >>> ((1#64:Word).toNat % 64))=_;rw [hbs.s3,hshr1],
      s4:=by change h.getReg .x20+0xffffffffffffffff#64=_;rw [hbs.s4,hsub1] },
    fun r h5 h11 h18 h19 h20 => by
     cases r <;> first
      | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
      | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
    fun _ => rfl⟩
   · change (h.getReg .x28 &&& 0xfffffffffffffffe#64)=retpc
     rw [ht3];exact hret
   · change (h.getReg .x19 &&& 1#64)=W64 (st.buf % 2)
     rw [hbs.s3,hand1]
   · change ((h.getReg .x11 <<< ((1#64:Word).toNat % 64)) ||| (h.getReg .x19 &&& 1#64))=_
     rw [hbs.s3,hand1];rfl
theorem step_read_bits_aux :
    ∀ k (_hk:0 < k) (_hklt:k < 64) (acc:Nat) (_hacc:acc < 2 ^ (64 - k))
     {h:MachineState} {st st':BitSt} {val:Nat},
     BlobAt h -> BitStAt h st ->
     readBitsAux k acc st=some (val,st') ->
     h.pc=PC_RB_LP ->
     h.getReg .x10=W64 k ->
     h.getReg .x11=W64 acc ->
     ∃ h' steps,steps ≤ 13*k /\ Steps emuKeygenImage h steps steps h' /\
      h'.pc=PV 68 /\
      h'.getReg .x11=W64 val /\
      h'.getReg .x1=h.getReg .x1 /\
      val < (acc+1)*2 ^ k /\
      BitStAt h' st' /\ BootRegsPreserved h h' .x25 /\ h'.getReg .x13=h.getReg .x13 /\ (∀ a,h'.getMem a=h.getMem a):=by
 intro k
 induction k with
 | zero => intro hk;om
 | succ k ih =>
  intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
  unfold readBitsAux at hcall
  cases hrb:readBit st with
  | none => rw [hrb] at hcall;cases hcall
  | some p =>
   rcases p with ⟨bit,st1⟩
   rw [hrb] at hcall;simp only [Bind.bind,Option.bind_some] at hcall
   have st_call:=vmBlk b_rb_call (by dc) h hpc trivial
   set h1:=b_rb_call.res.toState h
   have h1_bs:BitStAt h1 st :=
    { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=hbs.bufLt,remLe:=hbs.remLe,
      s2:=hbs.s2,s3:=hbs.s3,s4:=hbs.s4 }
   obtain ⟨h2,krb,hkrb,st_rb,h2_pc,_,h2_a1_raw,hbit,h2_bs,h2_pres,h2_mem⟩ :=
    step_read_bit (retpc:=PV 66) (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by dc)
   have hacc_lt:acc*2+bit < 2 ^ 64:=by
    have hpow:2 ^ (64 - (k+1))*2 ≤ 2 ^ 64:=by
     have:64 - (k+1)+1 ≤ 64:=by om
     calc 2 ^ (64 - (k+1))*2=2 ^ (64 - (k+1)+1):=(Nat.pow_succ _ _).symm
      _ ≤ 2 ^ 64:=Nat.pow_le_pow_right (by dc) this
    om
   have h2_a1:h2.getReg .x11=W64 (acc*2+bit):=by
    rw [h2_a1_raw]
    change ((h.getReg .x11 <<< 1) ||| W64 bit)=_
    rw [ha1]
    exact append_bit_nat hbit hacc_lt
   have h2_a0:h2.getReg .x10=W64 (k+1) :=
    (h2_pres .x10 (by dc) (by dc) (by dc) (by dc) (by dc)).trans ha0
   have st_step:=vmBlk b_rb_step (by dc) h2 h2_pc trivial
   set h3:=b_rb_step.res.toState h2
   have h3_a0:h3.getReg .x10=W64 k:=by
    change h2.getReg .x10+0xffffffffffffffff#64=_
    rw [h2_a0,bv_succ_add_neg1]
   have h3_a1:h3.getReg .x11=W64 (acc*2+bit):=h2_a1
   have h3_ra:h3.getReg .x1=h.getReg .x1 :=
    h2_pres .x1 (by dc) (by dc) (by dc) (by dc) (by dc)
   have h3_a3:h3.getReg .x13=h.getReg .x13 :=
    h2_pres .x13 (by dc) (by dc) (by dc) (by dc) (by dc)
   have h3_boot:BootRegsPreserved h h3 .x25 :=
    ⟨h2_pres .x2 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x8 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x9 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x16 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x24 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x25 (by dc) (by dc) (by dc) (by dc) (by dc)⟩
   have h3_bs:BitStAt h3 st1 :=
    { posLe:=h2_bs.posLe,bsEq:=h2_bs.bsEq,bufLt:=h2_bs.bufLt,remLe:=h2_bs.remLe,
      s2:=h2_bs.s2,s3:=h2_bs.s3,s4:=h2_bs.s4 }
   have h3_mem:∀ a,h3.getMem a=h.getMem a:=h2_mem
   have h3_blob:BlobAt h3:=hblob.of_mem_eq h3_mem
   by_cases hk0:k=0
   · subst hk0
     simp only [readBitsAux,Option.some.injEq,Prod.mk.injEq] at hcall
     obtain ⟨rfl,rfl⟩:=hcall
     have h3_pc:h3.pc=PV 68:=by
      simp only [h3,Result.toState_pc,b_rb_step.res,E.eval,BinOp.eval,CmpOp.eval]
      simp only [show h2.getReg .x10+0xffffffffffffffff#64=0#64 from h3_a0];dc
     exact ⟨h3,1+krb+2,by om,
      Steps.of_eq ((st_call.trans st_rb).trans st_step)
       (by dsimp only [b_rb_call.res,b_rb_step.res])
       (by dsimp only [b_rb_call.res,b_rb_step.res]),
      h3_pc,h3_a1,h3_ra,by om,h3_bs,h3_boot,h3_a3,h3_mem⟩
   · have hnz:(W64 k != 0#64)=true:=bv_ofNat_bne_zero hk0 (by om)
     have h3_pc:h3.pc=PC_RB_LP:=by
      simp only [h3,Result.toState_pc,b_rb_step.res,E.eval,BinOp.eval,CmpOp.eval]
      simp only [show h2.getReg .x10+0xffffffffffffffff#64=W64 k from h3_a0,hnz];dc
     have hacc':acc*2+bit < 2 ^ (64 - k):=by
      have hpow:2 ^ (64 - k)=2 ^ (64 - (k+1))*2:=by
       rw [show 64 - k=(64 - (k+1))+1 by om,Nat.pow_succ]
      om
     obtain ⟨h4,ktail,hktail,st_tail,h4_pc,h4_a1,h4_ra,hval_lt,h4_bs,h4_boot,h4_a3,h4_mem⟩ :=
      ih (by om) (by om) (acc*2+bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
     have hval_lt':val < (acc+1)*2 ^ (k+1):=by
      have hpow:(acc*2+bit+1)*2 ^ k ≤ (acc+1)*2 ^ (k+1):=by
       rw [Nat.pow_succ];nlinarith
      om
     exact ⟨h4,1+krb+2+ktail,by om,
      Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
       (by dsimp only [b_rb_call.res,b_rb_step.res])
       (by dsimp only [b_rb_call.res,b_rb_step.res]),
      h4_pc,h4_a1,h4_ra.trans h3_ra,hval_lt',h4_bs,
      h3_boot.trans h4_boot,h4_a3.trans h3_a3,fun a => (h4_mem a).trans (h3_mem a)⟩
theorem step_read_bits {h:MachineState} {k val:Nat} {st st':BitSt} {retpc:Word}
    (hk0:0 < k) (hklt:k < 64)
    (hblob:BlobAt h) (hbs:BitStAt h st)
    (hcall:readBits k st=some (val,st'))
    (hpc:h.pc=PC_READ_BITS)
    (ha0:h.getReg .x10=W64 k)
    (hra:h.getReg .x1=retpc)
    (hret:(retpc &&& 0xfffffffffffffffe#64)=retpc) :
    ∃ h' steps,steps ≤ 13*k+3 /\ Steps emuKeygenImage h steps steps h' /\
     h'.pc=retpc /\
     h'.getReg .x11=W64 val /\
     val < 2 ^ k /\
     BitStAt h' st' /\ BootRegsPreserved h h' .x25 /\ h'.getReg .x13=h.getReg .x13 /\ (∀ a,h'.getMem a=h.getMem a):=by
 have st_init:=vmBlk b_rb_init (by dc) h hpc trivial
 set h1:=b_rb_init.res.toState h
 have h1_bs:BitStAt h1 st :=
  { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=hbs.bufLt,remLe:=hbs.remLe,
    s2:=hbs.s2,s3:=hbs.s3,s4:=hbs.s4 }
 have h0_lt:0 < 2 ^ (64 - k):=Nat.two_pow_pos _
 obtain ⟨h2,kloop,hkloop,st_lp,h2_pc,h2_a1,h2_ra,hval_lt,h2_bs,h2_boot,h2_a3,h2_mem⟩ :=
  step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl
 have st_ret:=vmBlk b_rb_ret (by dc) h2 h2_pc trivial
 set h3:=b_rb_ret.res.toState h2
 refine ⟨h3,1+kloop+1,by om,
  Steps.of_eq ((st_init.trans st_lp).trans st_ret)
   (by dsimp only [b_rb_init.res,b_rb_ret.res])
   (by dsimp only [b_rb_init.res,b_rb_ret.res]),
  ?_,?_,by simpa using hval_lt,
  { posLe:=h2_bs.posLe,bsEq:=h2_bs.bsEq,bufLt:=h2_bs.bufLt,remLe:=h2_bs.remLe,
    s2:=h2_bs.s2,s3:=h2_bs.s3,s4:=h2_bs.s4 },
  h2_boot,h2_a3,h2_mem⟩
 · change (h2.getReg .x1 &&& 0xfffffffffffffffe#64)=retpc
   have h1_ra:h1.getReg .x1=retpc:=hra
   rw [h2_ra,h1_ra];exact hret
 · change h2.getReg .x11=_;exact h2_a1
private def sumBytes:List Byte -> Nat
 | [] => 0
 | b :: bs => b.toNat+sumBytes bs
theorem step_huff_dec_aux (ordOnly:Bool) (tblOff tblLen:Nat)
    (htbl_end:tblOff+tblLen ≤ vmKgData.length)
    (htbl_hdr:MAX_HLEN ≤ tblLen)
    (hord_valid:ordOnly=true -> tblOff+8+256 ≤ vmKgData.length) :
    ∀ (cnts:List Byte) (step code idx:Nat)
     {h:MachineState} {st st':BitSt} {sym:Nat} {retpc:Word},
     step+cnts.length=huffLevels ordOnly ->
     cnts=((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop step ->
     idx+sumBytes cnts ≤ 256 ->
     code < 2 ^ step ->
     BlobAt h -> BitStAt h st ->
     huffDecAux ordOnly (((vmKgData.drop tblOff).take tblLen).drop 8) cnts code idx st=some (sym,st') ->
     h.pc=PC_HD_LP ->
     h.getReg .x10=W64 (VM_DATA_BASE+tblOff+step) ->
     h.getReg .x11=W64 code ->
     h.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+idx) ->
     h.getReg .x1=retpc ->
     (retpc &&& 0xfffffffffffffffe#64)=retpc ->
     ∃ h' steps,steps ≤ 17*cnts.length+6 /\ Steps emuKeygenImage h steps steps h' /\
      h'.pc=retpc /\
      (if ordOnly then h'.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+sym) /\
          h'.getReg .x14=W64 (VM_DATA_BASE - 175+tblOff+sym) <<< 3 ∧ (∀ b:Byte,vmKgData[tblOff+8+sym]?=some b -> h'.getReg .x25=b.signExtend 64)
       else h'.getReg .x25=(BitVec.ofNat 8 sym).signExtend 64) /\
      sym < 256 /\
      BitStAt h' st' /\ BootRegsPreserved h h' .x21 /\ (∀ a,h'.getMem a=h.getMem a):=by
 intro cnts
 induction cnts with
 | nil =>
  intro step code idx h st st' sym retpc _ _ _ _ _ _ hcall
  simp [huffDecAux] at hcall
 | cons cb rest ih =>
  intro step code idx h st st' sym retpc hlen hcnts hsum hcode hblob hbs hcall hpc ha0 ha1 ha3 hra hret
  unfold huffDecAux at hcall
  cases hrb:readBit st with
  | none => rw [hrb] at hcall;cases hcall
  | some p =>
   rcases p with ⟨bit,st1⟩
   rw [hrb] at hcall;simp only [Bind.bind,Option.bind_some] at hcall
   have st_call:=vmBlk b_hd_call (by dc) h hpc trivial
   set h1:=b_hd_call.res.toState h
   have h1_bs:BitStAt h1 st :=
    { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=hbs.bufLt,remLe:=hbs.remLe,
      s2:=hbs.s2,s3:=hbs.s3,s4:=hbs.s4 }
   obtain ⟨h2,krb,hkrb,st_rb,h2_pc,_,h2_a1_raw,hbit,h2_bs,h2_pres,h2_mem⟩ :=
    step_read_bit (retpc:=PV 73) (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by dc)
   have levels_le:huffLevels ordOnly ≤ MAX_HLEN:=by cases ordOnly <;> dc
   have hstep_lt:step < MAX_HLEN:=by simp only [List.length_cons] at hlen;om
   have hcode_lt:code*2+bit < 2 ^ (step+1):=by rw [Nat.pow_succ];om
   have hcode_64:code*2+bit < 2 ^ 64:=by
    have:2 ^ (step+1) ≤ 2 ^ MAX_HLEN:=Nat.pow_le_pow_right (by dc) (by om)
    unfold MAX_HLEN at this;om
   have h2_a1:h2.getReg .x11=W64 (code*2+bit):=by
    rw [h2_a1_raw]
    change ((h.getReg .x11 <<< 1) ||| W64 bit)=_
    rw [ha1]
    exact append_bit_nat hbit hcode_64
   have h2_a0:h2.getReg .x10=W64 (VM_DATA_BASE+tblOff+step) :=
    (h2_pres .x10 (by dc) (by dc) (by dc) (by dc) (by dc)).trans ha0
   have h2_a3:h2.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+idx) :=
    (h2_pres .x13 (by dc) (by dc) (by dc) (by dc) (by dc)).trans ha3
   have h2_ra:h2.getReg .x1=retpc :=
    (h2_pres .x1 (by dc) (by dc) (by dc) (by dc) (by dc)).trans hra
   have hpos_lt:tblOff+step < vmKgData.length:=by om
   have hcb_eq:cb=vmKgData[tblOff+step]'hpos_lt:=by
    have h0:=congrArg (fun l => l[0]?) hcnts
    simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero,List.getElem?_take,
     if_pos (show step < huffLevels ordOnly by simp only [List.length_cons] at hlen;om),List.getElem?_eq_getElem hpos_lt,Option.some.injEq] at h0
    exact h0
   have hf_lbu:fetch emuKeygenImage h2=some (.base (.LBU .x6 .x10 0#12)):=by
    rw [vm_fetch_word 73 0x54303#32 (by dc) h2 h2_pc];rfl
   have hv_lbu:accessValid (h2.getReg .x10+signExtend12 0#12) 1=true:=by
    rw [h2_a0,show signExtend12 0#12=0#64 from rfl,BVZ]
    have heq:VM_DATA_BASE+tblOff+step=VM_DATA_BASE+(tblOff+step):=by om
    rw [heq];exact blob_addr_valid _ hpos_lt
   have st_lbu:=Steps_of_lbu hf_lbu hv_lbu
   set h3:=(h2.setReg .x6 ((h2.getByte (h2.getReg .x10+signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc+4#64)
   have h3_pc:h3.pc=PV 74:=by change h2.pc+4#64=PV 74;rw [h2_pc];dc
   have h3_t1:h3.getReg .x6=W64 cb.toNat:=by
    have hg:h3.getReg .x6=(h2.getByte (h2.getReg .x10+signExtend12 0#12)).zeroExtend 64:=by
     simp [h3,MGR,MachineState.getReg_setReg_eq]
    rw [hg,h2_a0,show signExtend12 0#12=0#64 from rfl,BVZ]
    have heq:VM_DATA_BASE+tblOff+step=VM_DATA_BASE+(tblOff+step):=by om
    rw [heq]
    have hgetb:h2.getByte (W64 (VM_DATA_BASE+(tblOff+step)))=cb:=by
     rw [hcb_eq];exact (hblob.of_mem_eq h2_mem) _ hpos_lt
    rw [hgetb];apply BVE
    simp [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
   have h3_a0:h3.getReg .x10=W64 (VM_DATA_BASE+tblOff+step):=by
    simpa [h3,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h2_a0
   have h3_a1:h3.getReg .x11=W64 (code*2+bit):=by
    simpa [h3,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h2_a1
   have h3_a3:h3.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+idx):=by
    simpa [h3,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h2_a3
   have h3_ra:h3.getReg .x1=retpc:=by
    simpa [h3,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h2_ra
   have h3_boot:BootRegsPreserved h h3 .x21 :=
    ⟨h2_pres .x2 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x8 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x9 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x16 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x24 (by dc) (by dc) (by dc) (by dc) (by dc),
     h2_pres .x21 (by dc) (by dc) (by dc) (by dc) (by dc)⟩
   have st_cmp:=vmBlk b_hd_cmp (by dc) h3 h3_pc trivial
   set h4:=b_hd_cmp.res.toState h3
   have hcb_lt:cb.toNat < 256:=cb.isLt
   have hult_eq :
       BitVec.ult (W64 (code*2+bit) - W64 cb.toNat)
        (W64 (VM_DATA_BASE - 175+tblOff+idx)+W64 cb.toNat) =
       decide (¬ code*2+bit < cb.toNat):=by
    have h9:2 ^ (step+1) ≤ 512:=Nat.pow_le_pow_right (by decide:0 < 2) (show step+1 ≤ 9 by unfold MAX_HLEN at hstep_lt;om)
    rw [vmKgData_len] at htbl_end
    simp only [sumBytes] at hsum
    simp only [BitVec.ult,BitVec.toNat_sub,BVA,BVO,VM_DATA_BASE]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    om
   by_cases hhit:code*2+bit < cb.toNat
   ·
    simp only [hhit,↓reduceIte] at hcall
    have hord_lt:idx+(code*2+bit) < 256:=by
     simp only [sumBytes] at hsum;om
    have h4_pc:h4.pc=PC_HD_HIT:=by
     simp only [h4,Result.toState_pc,b_hd_cmp.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [h3_a1,h3_t1,h3_a3,hult_eq,decide_eq_false (not_not.mpr hhit)];dc
    have st_hit:=vmBlk b_hd_hit (by dc) h4 h4_pc trivial
    set h5:=b_hd_hit.res.toState h4
    have h5_a3:h5.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+(idx+(code*2+bit))):=by
     change (h3.getReg .x13+h3.getReg .x6)+(h3.getReg .x11 - h3.getReg .x6)=_
     have cancel:∀ a b c:Word,a+c+(b - c)=a+b:=by
      intro a b c
      rw [add_assoc,add_comm c,sub_add_cancel]
     rw [cancel]
     rw [h3_a3,h3_a1];apply BVE
     simp only [BVA,BVO,VM_DATA_BASE]
     rw [vmKgData_len] at htbl_end;om
    have h5_pc:h5.pc=PV 79:=rfl
    have hf_lb:fetch emuKeygenImage h5=some (.base (.LB .x25 .x13 183#12)):=by
     rw [vm_fetch_word 79 0xb768c83#32 (by dc) h5 h5_pc];rfl
    cases ordOnly with
    | true =>
     simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hcall
     obtain ⟨rfl,rfl⟩:=hcall
     have hsym_pos_lt:tblOff+8+(idx+(code*2+bit)) < vmKgData.length:=by
      have:=hord_valid rfl;om
     have haddr_sym:h5.getReg .x13+signExtend12 183#12 =
         W64 (VM_DATA_BASE+(tblOff+8+(idx+(code*2+bit)))):=by
      rw [h5_a3,show signExtend12 183#12=183#64 from by dc]
      apply BVE
      simp only [BVA,BVO,VM_DATA_BASE,MAX_HLEN]
      rw [vmKgData_len] at hsym_pos_lt;om
     have hv_lb:accessValid (h5.getReg .x13+signExtend12 183#12) 1=true:=by
      rw [haddr_sym];exact blob_addr_valid _ hsym_pos_lt
     have st_lb:=Steps.of_lb hf_lb hv_lb
     set h6:=(h5.setReg .x25 ((h5.getByte (h5.getReg .x13+signExtend12 183#12)).signExtend 64)).setPC (h5.pc+4#64)
     have h6_pc:h6.pc=PV 80:=by change h5.pc+4#64=PV 80;rw [h5_pc];dc
     have st_ret:=vmBlk b_hd_ret (by dc) h6 h6_pc trivial
     set h7:=b_hd_ret.res.toState h6
     refine ⟨h7,1+krb+1+4+1+1+2,by simp only [List.length_cons];om,
      Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
       (by dsimp only [b_hd_call.res,b_hd_cmp.res,b_hd_hit.res,b_hd_ret.res])
       (by dsimp only [b_hd_call.res,b_hd_cmp.res,b_hd_hit.res,b_hd_ret.res]),
      ?_,?_,hord_lt,
      { posLe:=h2_bs.posLe,bsEq:=h2_bs.bsEq,bufLt:=h2_bs.bufLt,remLe:=h2_bs.remLe,
        s2:=h2_bs.s2,s3:=h2_bs.s3,s4:=h2_bs.s4 },
      h3_boot,h2_mem⟩
     · change (h6.getReg .x1 &&& 0xfffffffffffffffe#64)=retpc
       have h5_ra:h5.getReg .x1=retpc:=h3_ra
       have h6_ra:h6.getReg .x1=retpc:=by
        simpa [h6,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h5_ra
       rw [h6_ra];exact hret
     · simp only [↓reduceIte]
       have h6_a3:h6.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+(idx+(code*2+bit))):=by
        simpa [h6,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h5_a3
       refine ⟨h6_a3,?_,?_⟩
       · change h6.getReg .x13 <<< (3:Nat)=_
         rw [h6_a3]
       · intro b hb
         change h6.getReg .x25=_
         have hg:h6.getReg .x25=(h5.getByte (h5.getReg .x13+signExtend12 183#12)).signExtend 64:=by
          simp [h6,MGR,MachineState.getReg_setReg_eq]
         have he:vmKgData[tblOff+8+(idx+(code*2+bit))]'hsym_pos_lt=b:=(List.getElem?_eq_some_iff.mp hb).2
         rw [hg,haddr_sym,(hblob.of_mem_eq (h':=h5) h2_mem) _ hsym_pos_lt,he]
    | false =>
     simp only [Bool.false_eq_true,↓reduceIte] at hcall
     cases hgetsym:(((vmKgData.drop tblOff).take tblLen).drop 8)[idx+(code*2+bit)]? with
     | none => rw [hgetsym] at hcall;cases hcall
     | some sb =>
      rw [hgetsym] at hcall
      simp only [Bind.bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at hcall
      obtain ⟨rfl,rfl⟩:=hcall
      have hsym_idx_lt:idx+(code*2+bit) < tblLen - 8:=by
       have:=(List.getElem?_eq_some_iff.mp hgetsym).1
       simp only [List.length_drop,List.length_take] at this;om
      have hsym_pos_lt:tblOff+8+(idx+(code*2+bit)) < vmKgData.length:=by om
      have hsb_eq:sb=vmKgData[tblOff+8+(idx+(code*2+bit))]'hsym_pos_lt:=by
       rw [List.getElem?_drop,List.getElem?_take,if_pos (by om),List.getElem?_drop,
           List.getElem?_eq_getElem (by om)] at hgetsym
       have:=Option.some.inj hgetsym
       have heq_idx:tblOff+(8+(idx+(code*2+bit))) =
           tblOff+8+(idx+(code*2+bit)):=by om
       simpa [heq_idx] using this.symm
      have haddr_sym:h5.getReg .x13+signExtend12 183#12 =
          W64 (VM_DATA_BASE+(tblOff+8+(idx+(code*2+bit)))):=by
       rw [h5_a3,show signExtend12 183#12=183#64 from by dc]
       apply BVE
       simp only [BVA,BVO,VM_DATA_BASE,MAX_HLEN]
       rw [vmKgData_len] at hsym_pos_lt;om
      have hv_lb:accessValid (h5.getReg .x13+signExtend12 183#12) 1=true:=by
       rw [haddr_sym];exact blob_addr_valid _ hsym_pos_lt
      have st_lb:=Steps.of_lb hf_lb hv_lb
      set h6:=(h5.setReg .x25 ((h5.getByte (h5.getReg .x13+signExtend12 183#12)).signExtend 64)).setPC (h5.pc+4#64)
      have h6_pc:h6.pc=PV 80:=by change h5.pc+4#64=PV 80;rw [h5_pc];dc
      have h6_a0:h6.getReg .x25=(BitVec.ofNat 8 sb.toNat).signExtend 64:=by
       have hg:h6.getReg .x25=(h5.getByte (h5.getReg .x13+signExtend12 183#12)).signExtend 64:=by
        simp [h6,MGR,MachineState.getReg_setReg_eq]
       rw [hg,haddr_sym]
       have hgetb:h5.getByte (W64 (VM_DATA_BASE+(tblOff+8+(idx+(code*2+bit)))))=sb:=by
        rw [hsb_eq];exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
       rw [hgetb];simp [BitVec.ofNat_toNat]
      have st_ret:=vmBlk b_hd_ret (by dc) h6 h6_pc trivial
      set h7:=b_hd_ret.res.toState h6
      refine ⟨h7,1+krb+1+4+1+1+2,by simp only [List.length_cons];om,
       Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
        (by dsimp only [b_hd_call.res,b_hd_cmp.res,b_hd_hit.res,b_hd_ret.res])
        (by dsimp only [b_hd_call.res,b_hd_cmp.res,b_hd_hit.res,b_hd_ret.res]),
       ?_,?_,sb.isLt,
       { posLe:=h2_bs.posLe,bsEq:=h2_bs.bsEq,bufLt:=h2_bs.bufLt,remLe:=h2_bs.remLe,
         s2:=h2_bs.s2,s3:=h2_bs.s3,s4:=h2_bs.s4 },
       h3_boot,h2_mem⟩
      · change (h6.getReg .x1 &&& 0xfffffffffffffffe#64)=retpc
        have h5_ra:h5.getReg .x1=retpc:=h3_ra
        have h6_ra:h6.getReg .x1=retpc:=by
         simpa [h6,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h5_ra
        rw [h6_ra];exact hret
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact h6_a0
   ·
    simp only [hhit,↓reduceIte] at hcall
    have h4_pc:h4.pc=PV 72:=by
     simp only [h4,Result.toState_pc,b_hd_cmp.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [h3_a1,h3_t1,h3_a3,hult_eq,decide_eq_true hhit];dc
    let h5:=h4
    have h5_a1:h5.getReg .x11=W64 (code*2+bit - cb.toNat):=by
     change h3.getReg .x11 - h3.getReg .x6=_
     rw [h3_a1,h3_t1];apply BVE
     simp only [BitVec.toNat_sub,BVO]
     rw [NML hcode_64,NML (by om:cb.toNat < 2 ^ 64)]
     have hge:cb.toNat ≤ code*2+bit:=by om
     have hsub_lt:code*2+bit - cb.toNat < 2 ^ 64:=by om
     rw [NML hsub_lt]
     om
    have h5_a3:h5.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+(idx+cb.toNat)):=by
     change h3.getReg .x13+h3.getReg .x6=_
     rw [h3_a3,h3_t1];apply BVE
     simp only [BVA,BVO,VM_DATA_BASE]
     simp only [sumBytes] at hsum;rw [vmKgData_len] at htbl_end;om
    have h5_a0:h5.getReg .x10=W64 (VM_DATA_BASE+tblOff+(step+1)):=by
     change h3.getReg .x10+1#64=_
     rw [h3_a0];apply BVE
     simp only [BVA,BVO,VM_DATA_BASE]
     rw [vmKgData_len] at hpos_lt;om
    have hrest_eq:rest=((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop (step+1):=by
     have hdrop_succ:∀ (l:List Byte) (n:Nat),l.drop (n+1)=(l.drop n).tail:=by
      intro l n;induction n generalizing l with
      | zero => cases l <;> rfl
      | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
     rw [hdrop_succ,← hcnts];rfl
    have h5_bs:BitStAt h5 st1 :=
     { posLe:=h2_bs.posLe,bsEq:=h2_bs.bsEq,bufLt:=h2_bs.bufLt,remLe:=h2_bs.remLe,
       s2:=h2_bs.s2,s3:=h2_bs.s3,s4:=h2_bs.s4 }
    obtain ⟨h6,ktail,hktail,st_tail,h6_pc,h6_res,hsym_lt,h6_bs,h6_boot,h6_mem⟩ :=
     ih (step+1) (code*2+bit - cb.toNat) (idx+cb.toNat)
      (by simp only [List.length_cons] at hlen;om) hrest_eq
      (by simp only [sumBytes] at hsum;om) (by om)
      (hblob.of_mem_eq (h':=h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_ra hret
    exact ⟨h6,1+krb+1+4+ktail,by simp only [List.length_cons];om,
     Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
      (by dsimp only [b_hd_call.res,b_hd_cmp.res])
      (by dsimp only [b_hd_call.res,b_hd_cmp.res]),
     h6_pc,h6_res,hsym_lt,h6_bs,
     h3_boot.trans h6_boot,fun a => (h6_mem a).trans (h2_mem a)⟩
theorem step_huff_dec (ordOnly:Bool) (tblOff tblLen:Nat)
    (htbl_end:tblOff+tblLen ≤ vmKgData.length)
    (htbl_hdr:MAX_HLEN ≤ tblLen)
    (hsum:sumBytes ((vmKgData.drop tblOff).take (huffLevels ordOnly)) ≤ 256)
    (hord_valid:ordOnly=true -> tblOff+8+256 ≤ vmKgData.length)
    {h:MachineState} {st st':BitSt} {sym:Nat} {retpc:Word}
    (hblob:BlobAt h) (hbs:BitStAt h st)
    (hcall:huffDecMode ordOnly ((vmKgData.drop tblOff).take tblLen) st=some (sym,st'))
    (hpc:h.pc=PC_HUFF_DEC)
    (ha0:h.getReg .x10=W64 (VM_DATA_BASE+tblOff))
    (hra:h.getReg .x1=retpc)
    (hret:(retpc &&& 0xfffffffffffffffe#64)=retpc) :
    ∃ h' steps,steps ≤ 165 /\ Steps emuKeygenImage h steps steps h' /\
     h'.pc=retpc /\
     (if ordOnly then h'.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+sym) /\
           h'.getReg .x14=W64 (VM_DATA_BASE - 175+tblOff+sym) <<< 3 ∧ (∀ b:Byte,vmKgData[tblOff+8+sym]?=some b -> h'.getReg .x25=b.signExtend 64)
      else h'.getReg .x25=(BitVec.ofNat 8 sym).signExtend 64) /\
     sym < 256 /\
     BitStAt h' st' /\ BootRegsPreserved h h' .x21 /\ (∀ a,h'.getMem a=h.getMem a):=by
 have st_init:=vmBlk b_hd_init (by dc) h hpc trivial
 set h1:=b_hd_init.res.toState h
 have levels_le:huffLevels ordOnly ≤ MAX_HLEN:=by cases ordOnly <;> dc
 have htake_eq:((vmKgData.drop tblOff).take tblLen).take (huffLevels ordOnly) =
     (vmKgData.drop tblOff).take (huffLevels ordOnly):=by
  rw [List.take_take,Nat.min_eq_left (le_trans levels_le htbl_hdr)]
 have hcnts_len:((vmKgData.drop tblOff).take (huffLevels ordOnly)).length=huffLevels ordOnly:=by
  simp only [List.length_take,List.length_drop];om
 unfold huffDecMode at hcall
 rw [htake_eq] at hcall
 have h1_bs:BitStAt h1 st :=
  { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=hbs.bufLt,remLe:=hbs.remLe,
    s2:=hbs.s2,s3:=hbs.s3,s4:=hbs.s4 }
 have h1_a0:h1.getReg .x10=W64 (VM_DATA_BASE+tblOff+0):=by
  change h.getReg .x10=_;rw [ha0];simp
 have h1_a3:h1.getReg .x13=W64 (VM_DATA_BASE - 175+tblOff+0):=by
  change h.getReg .x10+0xffffffffffffff51#64=_
  rw [ha0]
  apply BVE
  simp only [BVA,BVO,VM_DATA_BASE]
  rw [vmKgData_len] at htbl_end
  om
 obtain ⟨h2,ktail,hktail,st_tail,h2_pc,h2_res,hsym_lt,h2_bs,h2_boot,h2_mem⟩ :=
  step_huff_dec_aux ordOnly tblOff tblLen htbl_end htbl_hdr hord_valid
   ((vmKgData.drop tblOff).take (huffLevels ordOnly)) 0 0 0
   (by om) rfl (by om) (by dc)
   (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 hra hret
 exact ⟨h2,2+ktail,by rw [hcnts_len] at hktail;unfold MAX_HLEN at levels_le;om,
  Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_hd_init.res]) (by dsimp only [b_hd_init.res]),
  h2_pc,h2_res,hsym_lt,h2_bs,h2_boot,h2_mem⟩
private theorem sumBytes_tTag:sumBytes ((vmKgData.drop OFF_T_TAG).take (huffLevels true)) ≤ 256:=by decide +kernel
private theorem sumBytes_tReg:sumBytes ((vmKgData.drop OFF_T_REG).take (huffLevels true)) ≤ 256:=by decide +kernel
private theorem sumBytes_tImm:sumBytes ((vmKgData.drop OFF_T_IMM).take (huffLevels false)) ≤ 256:=by decide +kernel
theorem step_huff_reg {h:MachineState} {st st':BitSt} {sym:Nat} {retpc:Word}
    (hblob:BlobAt h) (hbs:BitStAt h st)
    (hcall:vmRegDecode vmTReg st=some (sym,st'))
    (hpc:h.pc=PC_HUFF_REG)
    (hsp:h.getReg .x2=W64 VM_DATA_BASE)
    (hra:h.getReg .x1=retpc)
    (hret:(retpc &&& 0xfffffffffffffffe#64)=retpc) :
    ∃ h' steps,steps ≤ 166 /\ Steps emuKeygenImage h steps steps h' /\
     h'.pc=retpc /\
     (h'.getReg .x14).truncate 8=(W64 sym).truncate 8 /\
     sym < 256 /\
     BitStAt h' st' /\ BootRegsPreserved h h' .x21 /\ (∀ a,h'.getMem a=h.getMem a):=by
 unfold vmRegDecode at hcall
 cases hd:huffDecMode true vmTReg st with
 | none => simp [hd] at hcall
 | some z =>
  obtain ⟨idx,bs⟩:=z
  simp [hd] at hcall
  obtain ⟨rfl,rfl⟩:=hcall
  exact aux idx bs hd
 where
 aux (idx:Nat) (bs:BitSt) (hd:huffDecMode true vmTReg st=some (idx,bs)) :
  ∃ h' steps,steps ≤ 166 /\ Steps emuKeygenImage h steps steps h' /\
   h'.pc=retpc /\
   (h'.getReg .x14).truncate 8=(W64 ((regOffset idx).truncate 8).toNat).truncate 8 /\
   ((regOffset idx).truncate 8).toNat < 256 /\
   BitStAt h' bs /\ BootRegsPreserved h h' .x21 /\ (∀ a,h'.getMem a=h.getMem a):=by
  have st_r:=vmBlk b_huff_reg (by dc) h hpc trivial
  set h1:=b_huff_reg.res.toState h
  have h1_a0:h1.getReg .x10=W64 (VM_DATA_BASE+OFF_T_REG):=by
   change h.getReg .x2+W64 OFF_T_REG=_
   rw [hsp];dc
  have h1_bs:BitStAt h1 st :=
   { posLe:=hbs.posLe,bsEq:=hbs.bsEq,bufLt:=hbs.bufLt,remLe:=hbs.remLe,
     s2:=hbs.s2,s3:=hbs.s3,s4:=hbs.s4 }
  obtain ⟨h2,kdec,hkdec,st_dec,h2_pc,h2_a0,hsym_lt,h2_bs,h2_boot,h2_mem⟩ :=
   step_huff_dec true OFF_T_REG MAX_HLEN (by rw [vmKgData_len];dc) (by dc)
    sumBytes_tReg (by intro _;rw [vmKgData_len];dc) (hblob.of_mem_eq (h':=h1) (fun _ => rfl)) h1_bs hd rfl h1_a0 hra hret
  refine ⟨h2,1+kdec,by om,
   Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
   h2_pc,?_,((regOffset idx).truncate 8).isLt,h2_bs,h2_boot,h2_mem⟩
  rw [h2_a0.2.1]
  change (regOffset idx).truncate 8=_
  generalize (regOffset idx).truncate 8=v
  revert v
  decide +kernel
private theorem uops_dword_valid (idx:Nat) (hi:idx < N_UOPS) :
    accessValid (VM_UOPS+W64 (8*idx)) 8=true:=by
 apply accessValid_of_nat _ 8
 · simp only [VM_UOPS,N_UOPS,MEMORY_BYTES,BVA,BVO] at hi ⊢;om
 · simp only [VM_UOPS,N_UOPS,BVA,BVO] at hi ⊢;om
private theorem step_lz_cp {h0:MachineState} (bias:Word) (dist:Nat) (hd_pos:0 < dist) :
    ∀ (len:Nat) (_hlen:0 < len) {acc acc':List Word} {st:BitSt} {h:MachineState},
     dist ≤ acc.length ->
     acc.length+len ≤ N_UOPS ->
     lzCopyAux bias dist len acc=some acc' ->
     BootInv h h0 acc st ->
     h.pc=PC_LZ_CP ->
     (h.getReg .x8 - h.getReg .x11)+0xfffffffffffffff8#64=VM_UOPS+W64 (8*(acc.length - dist)) ->
     h.getReg .x7 =bias ->
     h.getReg .x25=W64 len ->
     ∃ h',Steps emuKeygenImage h (7*len) (7*len) h' /\
      h'.pc=PV 24 /\
      BootInv h' h0 acc' st /\
      acc'.length=acc.length+len:=by
 intro len
 induction len with
 | zero => intro hlen;om
 | succ len ih =>
  intro _ acc acc' st h hd_le hcap hlz hinv hpc ht0 ht2 hs9
  unfold lzCopyAux at hlz
  have hdm1:dist - 1 < acc.length:=by om
  rw [List.getElem?_eq_getElem hdm1] at hlz
  simp only [Bind.bind,Option.bind_some] at hlz
  set w:=acc[dist - 1]'hdm1
  have hsrc_lt:acc.length - dist < acc.length:=by om
  have hsrc_val:h.getMem (VM_UOPS+W64 (8*(acc.length - dist)))=w:=by
   rw [hinv.uops (acc.length - dist) hsrc_lt,List.getElem_reverse]
   congr 1;om
  have haddr:=ht0
  rw [hinv.s0] at haddr
  have hobl:b_lz_cp.res.obligs h:=by
   simp only [Result.obligs,b_lz_cp.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    BinOp.eval,haddr,hinv.s0,BVZ]
   exact ⟨uops_dword_valid acc.length (by om),uops_dword_valid (acc.length - dist) (by om)⟩
  have st1:=vmBlk b_lz_cp (by dc) h hpc hobl
  set h1:=b_lz_cp.res.toState h
  have h1_mem:∀ a,h1.getMem a =
      if a=VM_UOPS+W64 (8*acc.length) then w+bias else h.getMem a:=by
   intro a
   simp only [h1,Result.toState_getMem,b_lz_cp.res,memEval,Addr.eval,E.eval,BinOp.eval,
    haddr,ht2,hinv.s0,BVZ,hsrc_val]
  have h1_s0:h1.getReg .x8=VM_UOPS+W64 (8*((w+bias) :: acc).length):=by
   change h.getReg .x8+8#64=_
   rw [hinv.s0];simp only [List.length_cons]
   apply BVE
   simp only [VM_UOPS,N_UOPS,BVA,BVO] at hcap ⊢;om
  have h1_t0:(h1.getReg .x8 - h1.getReg .x11)+0xfffffffffffffff8#64=VM_UOPS+W64 (8*(((w+bias) :: acc).length - dist)):=by
   change ((h.getReg .x8+8#64) - h.getReg .x11)+0xfffffffffffffff8#64=_
   rw [show ∀ a b:Word,(a+8#64) - b+0xfffffffffffffff8#64 =
       a - b+0xfffffffffffffff8#64+8#64 by intros;abel,ht0]
   simp only [List.length_cons]
   apply BVE
   simp only [VM_UOPS,N_UOPS,BVA,BVO] at hcap hd_le ⊢;om
  have h1_s9:h1.getReg .x25=W64 len:=by
   change h.getReg .x25+0xffffffffffffffff#64=_
   rw [hs9,bv_succ_add_neg1]
  have h1_inv:BootInv h1 h0 ((w+bias) :: acc) st :=
   { lenLe:=by simp;om
     sp:=hinv.sp,s0:=h1_s0,s1:=hinv.s1
     bs:={ posLe:=hinv.bs.posLe,bsEq:=hinv.bs.bsEq,bufLt:=hinv.bs.bufLt,
             remLe:=hinv.bs.remLe,s2:=hinv.bs.s2,s3:=hinv.bs.s3,s4:=hinv.bs.s4 }
     blob:=hinv.blob.of_set_uop (idx:=acc.length) (by om) (fun a hne => by rw [h1_mem,if_neg hne])
     uops:=fun i hi => by
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons]
      by_cases hilt:i < acc.length
      · rw [List.getElem_append_left (by rw [List.length_reverse];exact hilt),
            h1_mem,if_neg (uops_slot_ne_earlier acc.length i hilt (by om))]
        exact hinv.uops i hilt
      · have hieq:i=acc.length:=by om
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_reverse])]
        simp [h1_mem]
     zeroTail:=fun i hge hilt => by
      simp only [List.length_cons] at hge
      rw [h1_mem,if_neg (uops_slot_ne_later acc.length i (by om) hilt)]
      exact hinv.zeroTail i (by om) hilt
     outM:=fun a ha => by
      rw [h1_mem,if_neg (uops_slot_ne_outside acc.length (by om) ha)]
      exact hinv.outM a ha }
  by_cases hlen0:len=0
  · subst hlen0
    simp only [lzCopyAux,Option.some.injEq] at hlz
    subst hlz
    have h1_pc:h1.pc=PV 24:=by
     simp only [h1,Result.toState_pc,b_lz_cp.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [show h.getReg .x25+0xffffffffffffffff#64=0#64 from h1_s9];dc
    exact ⟨h1,Steps.of_eq st1 (by dsimp only [b_lz_cp.res]) (by dsimp only [b_lz_cp.res]),
     h1_pc,h1_inv,by simp⟩
  · have hnz:(W64 len != 0#64)=true:=bv_ofNat_bne_zero hlen0 (by unfold N_UOPS at hcap;om)
    have h1_pc:h1.pc=PC_LZ_CP:=by
     simp only [h1,Result.toState_pc,b_lz_cp.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [show h.getReg .x25+0xffffffffffffffff#64=W64 len from h1_s9,hnz];dc
    obtain ⟨h2,st2,h2_pc,h2_inv,h2_len⟩ :=
     ih (by om) (by simp;om) (by simp;om) hlz h1_inv h1_pc h1_t0 ht2 h1_s9
    exact ⟨h2,Steps.of_eq (st1.trans st2) (by dsimp only [b_lz_cp.res];ring) (by dsimp only [b_lz_cp.res];ring),
     h2_pc,h2_inv,by simp only [List.length_cons] at h2_len;omega⟩
private theorem boot_slot_valid (idx:Nat) (hi:idx < N_UOPS) :
    accessValid (VM_UOPS+W64 (8*idx)) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+1#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+2#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+3#64) 1=true /\
    accessValid (VM_UOPS+W64 (8*idx)+4#64) 4=true /\
    (VM_UOPS+W64 (8*idx)).toNat % 8=0 :=
 uop_ptr_valid idx hi
private theorem step_boot_imm {hl6:MachineState} {flB:Byte} {idx:Nat} {st4 st5:BitSt} {imm0:Word}
    (hl6_pc:hl6.pc=PV 41) (hl6_blob:BlobAt hl6) (hl6_bs:BitStAt hl6 st4)
    (hl6_s8:hl6.getReg .x24=W64 (flB.toNat &&& 28))
    (hl6_sp:hl6.getReg .x2=W64 VM_DATA_BASE)
    (hl6_s0:hl6.getReg .x8=VM_UOPS+W64 (8*idx))
    (hl6_s1:hl6.getReg .x9=VM_UOPS+W64 (8*N_UOPS))
    (himm_call:vmImmediate vmTImm st4=some (imm0,st5)) :
    ∃ h66 k66,k66 ≤ 460 /\ Steps emuKeygenImage hl6 k66 k66 h66 /\
     h66.pc=PV 51 /\ h66.getReg .x10=imm0 <<< immShiftAmt flB.toNat /\
     h66.getReg .x2=W64 VM_DATA_BASE /\
     h66.getReg .x8=VM_UOPS+W64 (8*idx) /\
     h66.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
     BitStAt h66 st5 /\ (∀ a,h66.getMem a=hl6.getMem a):=by
 unfold vmImmediate at himm_call
 cases him:huffDec vmTImm st4 with
 | none => rw [him] at himm_call;cases himm_call
 | some pim =>
  rcases pim with ⟨sym,st'⟩
  rw [him] at himm_call
  simp only [Bind.bind,Option.bind_some] at himm_call
  have st_imc:=vmBlk b_lit_imm_call (by dc) hl6 hl6_pc trivial
  set him1:=b_lit_imm_call.res.toState hl6
  have him1_a0:him1.getReg .x10=W64 (VM_DATA_BASE+OFF_T_IMM):=by
   change hl6.getReg .x2+W64 OFF_T_IMM=_
   rw [hl6_sp];dc
  have him1_bs:BitStAt him1 st4 :=
   { posLe:=hl6_bs.posLe,bsEq:=hl6_bs.bsEq,bufLt:=hl6_bs.bufLt,remLe:=hl6_bs.remLe,
     s2:=hl6_bs.s2,s3:=hl6_bs.s3,s4:=hl6_bs.s4 }
  obtain ⟨him2,kimd,hkimd,st_imd,him2_pc,him2_a0,hsym_lt,him2_bs,him2_boot,him2_mem⟩ :=
   step_huff_dec false OFF_T_IMM 26 (by rw [vmKgData_len];dc) (by dc)
    sumBytes_tImm (by intro h;cases h) (retpc:=PV 43) (hl6_blob.of_mem_eq (h':=him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by dc)
  simp only [Bool.false_eq_true,↓reduceIte] at him2_a0
  have st_chk:=vmBlk b_lit_imm_chk (by dc) him2 him2_pc trivial
  set him3:=b_lit_imm_chk.res.toState him2
  have hreach_scale :
      ∃ hsc ksc,ksc ≤ 450 /\ Steps emuKeygenImage hl6 ksc ksc hsc /\
       hsc.pc=PC_L_SCALE /\ hsc.getReg .x25=imm0 /\
       hsc.getReg .x24=W64 (flB.toNat &&& 28) /\
       hsc.getReg .x2=W64 VM_DATA_BASE /\
       hsc.getReg .x8=VM_UOPS+W64 (8*idx) /\
       hsc.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
       BitStAt hsc st5 /\ (∀ a,hsc.getMem a=hl6.getMem a):=by
   set symB:Byte:=BitVec.ofNat 8 sym
   have hsymB_toNat:symB.toNat=sym:=by
    simp [symB,BVO,NML hsym_lt]
   by_cases hwide:128 ≤ sym
   · simp only [hwide,↓reduceIte] at himm_call
     by_cases hbad:256 - sym=0 \/ 21 ≤ 256 - sym
     · rw [if_pos hbad] at himm_call;cases himm_call
     · rw [if_neg hbad] at himm_call
       have hw_pos:0 < 256 - sym:=by om
       have hw_lt:256 - sym < 21:=by om
       cases hrb:readBits (256 - sym) st' with
       | none => rw [hrb] at himm_call;cases himm_call
       | some prb =>
        rcases prb with ⟨raw,st''⟩
        rw [hrb] at himm_call
        simp only [Bind.bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at himm_call
        obtain ⟨rfl,rfl⟩:=himm_call
        have him3_pc:him3.pc=PV 44:=by
         simp only [him3,Result.toState_pc,b_lit_imm_chk.res,E.eval,BinOp.eval,CmpOp.eval]
         have hnlt:¬ sym < 128:=by om
         simp only [him2_a0,signExtend_byte_bge_zero_lt128 symB,hsymB_toNat,decide_eq_false hnlt];dc
        have st_irbc:=vmBlk b_lit_imm_rb (by dc) him3 him3_pc trivial
        set him4:=b_lit_imm_rb.res.toState him3
        have hwidth:=signExtend_byte_width symB (by om)
        rw [hsymB_toNat] at hwidth
        have him4_a0:him4.getReg .x10=W64 (256 - sym):=by
         change 0#64 - him2.getReg .x25=_
         rw [him2_a0]
         exact hwidth.1
        have him4_s9:him4.getReg .x25=0#64 - W64 (256 - sym):=by
         change him2.getReg .x25=_
         rw [him2_a0]
         exact hwidth.2
        have him4_bs:BitStAt him4 st' :=
         { posLe:=him2_bs.posLe,bsEq:=him2_bs.bsEq,bufLt:=him2_bs.bufLt,remLe:=him2_bs.remLe,
           s2:=him2_bs.s2,s3:=him2_bs.s3,s4:=him2_bs.s4 }
        obtain ⟨him5,krb,hkrb,st_irb,him5_pc,him5_a0,_,him5_bs,him5_boot,_,him5_mem⟩ :=
         step_read_bits (retpc:=PV 46) hw_pos (by om) (hl6_blob.of_mem_eq (h':=him4) him2_mem) him4_bs hrb rfl him4_a0 rfl (by dc)
        have st_sext:=vmBlk b_lit_imm_sext (by dc) him5 him5_pc trivial
        set him6:=b_lit_imm_sext.res.toState him5
        have him6_a0:him6.getReg .x25=sextNat raw (256 - sym):=by
         change ((him5.getReg .x11 <<< ((him5.getReg .x25).toNat % 64)).sshiftRight ((him5.getReg .x25).toNat % 64))=_
         rw [him5_a0,him5_boot.2.2.2.2.2.trans him4_s9,sub_zero_neg_mod64 (256 - sym) hw_pos hw_lt];rfl
        exact ⟨him6,2+kimd+1+2+krb+2,by om,
         Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_irb).trans st_sext)
          (by dsimp only [b_lit_imm_call.res,b_lit_imm_chk.res,b_lit_imm_rb.res,b_lit_imm_sext.res])
          (by dsimp only [b_lit_imm_call.res,b_lit_imm_chk.res,b_lit_imm_rb.res,b_lit_imm_sext.res]),
         rfl,him6_a0,
         him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s8),
         him5_boot.1.trans (him2_boot.1.trans hl6_sp),
         him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
         him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
         { posLe:=him5_bs.posLe,bsEq:=him5_bs.bsEq,bufLt:=him5_bs.bufLt,remLe:=him5_bs.remLe,
           s2:=him5_bs.s2,s3:=him5_bs.s3,s4:=him5_bs.s4 },
         fun a => (him5_mem a).trans (him2_mem a)⟩
   · simp only [hwide,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at himm_call
     obtain ⟨rfl,rfl⟩:=himm_call
     have him3_pc:him3.pc=PC_L_SCALE:=by
      simp only [him3,Result.toState_pc,b_lit_imm_chk.res,E.eval,BinOp.eval,CmpOp.eval]
      have hlt128:sym < 128:=by om
      simp only [him2_a0,signExtend_byte_bge_zero_lt128 symB,hsymB_toNat,decide_eq_true hlt128];dc
     exact ⟨him3,2+kimd+1,by om,
      Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
       (by dsimp only [b_lit_imm_call.res,b_lit_imm_chk.res])
       (by dsimp only [b_lit_imm_call.res,b_lit_imm_chk.res]),
      him3_pc,him2_a0,
      him2_boot.2.2.2.2.1.trans hl6_s8,
      him2_boot.1.trans hl6_sp,
      him2_boot.2.1.trans hl6_s0,
      him2_boot.2.2.1.trans hl6_s1,
      { posLe:=him2_bs.posLe,bsEq:=him2_bs.bsEq,bufLt:=him2_bs.bufLt,remLe:=him2_bs.remLe,
        s2:=him2_bs.s2,s3:=him2_bs.s3,s4:=him2_bs.s4 },
      him2_mem⟩
  obtain ⟨hsc,ksc,hksc,st_sc,hsc_pc,hsc_a0,hsc_s8,hsc_sp,hsc_s0,hsc_s1,hsc_bs,hsc_mem⟩:=hreach_scale
  have st_scale:=vmBlk b_lit_scale (by dc) hsc hsc_pc trivial
  set h66:=b_lit_scale.res.toState hsc
  have h66_a0:h66.getReg .x10=imm0 <<< immShiftAmt flB.toNat:=by
   change hsc.getReg .x25 <<<
    ((0x2030c000#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64)=_
   rw [hsc_a0,hsc_s8,imm_scale_shift_eq flB]
  exact ⟨h66,ksc+3,by om,
   Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_lit_scale.res]) (by dsimp only [b_lit_scale.res]),
   rfl,h66_a0,hsc_sp,hsc_s0,hsc_s1,
   { posLe:=hsc_bs.posLe,bsEq:=hsc_bs.bsEq,bufLt:=hsc_bs.bufLt,remLe:=hsc_bs.remLe,
     s2:=hsc_bs.s2,s3:=hsc_bs.s3,s4:=hsc_bs.s4 },
   hsc_mem⟩
private theorem literal_flags:∀ i:Fin 63,
    let f:=(vmTagInfo.getD (2*i.val+1) 0#8).toNat
    f &&& 128=0 -> f &&& 32=0 -> f &&& 2=0:=by decide +kernel
private theorem shcopy (b:Byte) :
    BitVec.slt (W64 b.toNat <<< ((62#64:Word).toNat % 64)) 0#64=decide (b.toNat &&& 2 ≠ 0):=by
 revert b;dc
private theorem shzero (b:Byte) (hb:¬(b.toNat &&& 2) ≠ 0) :
    ((W64 b.toNat <<< ((62#64:Word).toNat % 64)) == 0#64)=decide (b.toNat &&& 1=0):=by
 revert hb b;dc
private theorem sxByteLow (b:Byte) :
    (b.signExtend 64).truncate 8=(W64 b.toNat).truncate 8:=by
 revert b;dc
private theorem step_boot_lit {h0 h7:MachineState} {acc:List Word} {st1 st2 st3 st4 st5:BitSt}
    {opB flB:Byte} {rd8 rs1_8 rs2_8:Nat} {imm:Word}
    (hacc_lt:acc.length < N_UOPS)
    (h7_inv:BootInv h7 h0 acc st1) (h7_pc:h7.pc=PC_BOOT_LIT)
    (h7_s8:h7.getReg .x24=W64 flB.toNat)
    (h7_s9:h7.getReg .x25=opB.signExtend 64)
    (hflags:flB.toNat &&& 32=0 -> flB.toNat &&& 2=0)
    (hrd_call:(if flB.toNat &&& 32 != 0 then vmRegDecode vmTReg st1 else some (0,st1))=some (rd8,st2))
    (hrs1_call :
     (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8,st2)
      else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2
      else some (0,st2))=some (rs1_8,st3))
    (hrs2_call:(if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3))=some (rs2_8,st4))
    (himm_call :
     (if flB.toNat &&& 28 == 0 then some (0#64,st4)
      else do
       let (w0,st7) ← vmImmediate vmTImm st4
       some (w0 <<< immShiftAmt flB.toNat,st7))=some (imm,st5)) :
    let uop:=packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k,k ≤ 1020 /\ Steps emuKeygenImage h7 k k hl8 /\
     hl8.pc=PC_BOOT_LOOP /\ hl8.getReg .x21=PC_DECODE_LINK /\ BootInv hl8 h0 (uop :: acc) st5:=by
 intro uop
 have hslot:=boot_slot_valid acc.length hacc_lt
 have hzero0:h7.getMem (VM_UOPS+W64 (8*acc.length))=0#64 :=
  h7_inv.zeroTail acc.length le_rfl hacc_lt
 have hobl_op:b_lit_op.res.obligs h7:=by
  simp only [Result.obligs,b_lit_op.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
   h7_inv.s0,BVZ]
  exact ⟨hslot.2.2.2.2.2,hslot.1⟩
 have st_lop:=vmBlk b_lit_op (by dc) h7 h7_pc hobl_op
 set hl0:=b_lit_op.res.toState h7
 set w0:=replaceByte 0#64 0 ((W64 opB.toNat).truncate 8)
 have hl0_mem:∀ a,hl0.getMem a =
     if a=VM_UOPS+W64 (8*acc.length) then w0 else h7.getMem a:=by
  intro a
  simp only [hl0,Result.toState_getMem,b_lit_op.res,memEval,Addr.eval,E.eval,
   BinOp.eval,StoreKind.merge,h7_inv.s0,h7_s9,sxByteLow,BVZ]
  by_cases he:a=VM_UOPS+W64 (8*acc.length)
  · subst he;simp only [↓reduceIte,hzero0];rfl
  · rw [if_neg he,if_neg he]
 have hl0_blob:BlobAt hl0 :=
  h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl0_mem,if_neg hne])
 have hreach_rs2_entry :
     ∃ hl3 k12,k12 ≤ 350 /\ Steps emuKeygenImage hl0 k12 k12 hl3 /\
     hl3.pc=PC_L_RS2 /\ rd8 < 256 /\ rs1_8 < 256 /\
     hl3.getReg .x24=W64 flB.toNat /\
     hl3.getReg .x2=W64 VM_DATA_BASE /\
     hl3.getReg .x8=VM_UOPS+W64 (8*acc.length) /\
     hl3.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
     BitStAt hl3 st3 /\
     (∀ a,hl3.getMem a =
      if a=VM_UOPS+W64 (8*acc.length)
      then replaceByte (replaceByte w0 1 ((W64 rd8).truncate 8)) 2 ((W64 rs1_8).truncate 8)
      else h7.getMem a):=by
  by_cases hf1:(flB.toNat &&& 32) ≠ 0
  · have hf1b:(flB.toNat &&& 32 != 0)=true:=bne_iff_ne.mpr hf1
    simp only [hf1b,↓reduceIte,Bool.true_and] at hrd_call hrs1_call
    have hl0_pc:hl0.pc=PV 28:=by
     simp only [hl0,Result.toState_pc,b_lit_op.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [h7_s8,byte_flag_eq0 flB.toNat flB.isLt 32 (by dc),decide_eq_false hf1];dc
    have st_rdc:=vmBlk b_lit_rd_call (by dc) hl0 hl0_pc trivial
    set hr1:=b_lit_rd_call.res.toState hl0
    have hr1_bs:BitStAt hr1 st1 :=
     { posLe:=h7_inv.bs.posLe,bsEq:=h7_inv.bs.bsEq,bufLt:=h7_inv.bs.bufLt,remLe:=h7_inv.bs.remLe,
       s2:=h7_inv.bs.s2,s3:=h7_inv.bs.s3,s4:=h7_inv.bs.s4 }
    obtain ⟨hr2,krd,hkrd,st_rd,hr2_pc,hr2_a0,hrd_lt,hr2_bs,hr2_boot,hr2_mem⟩ :=
     step_huff_reg (retpc:=PV 29) (hl0_blob.of_mem_eq (h':=hr1) (fun _ => rfl)) hr1_bs hrd_call rfl h7_inv.sp rfl (by dc)
    have hobl_rdst:b_lit_rd_st.res.obligs hr2:=by
     simp only [Result.obligs,b_lit_rd_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      hr2_boot.2.1.trans h7_inv.s0]
     exact ⟨hslot.2.2.2.2.2,hslot.2.1⟩
    have st_rdst:=vmBlk b_lit_rd_st (by dc) hr2 hr2_pc hobl_rdst
    set hr3:=b_lit_rd_st.res.toState hr2
    set w1:=replaceByte w0 1 ((W64 rd8).truncate 8)
    have hr2_a0_t8:(hr2.getReg .x14).truncate 8=(W64 rd8).truncate 8:=hr2_a0
    have hr3_mem:∀ a,hr3.getMem a =
        if a=VM_UOPS+W64 (8*acc.length) then w1 else h7.getMem a:=by
     intro a
     simp only [hr3,Result.toState_getMem,b_lit_rd_st.res,memEval,Addr.eval,E.eval,
      BinOp.eval,StoreKind.merge,hr2_boot.2.1.trans h7_inv.s0,hr2_a0_t8,BVZ]
     by_cases he:a=VM_UOPS+W64 (8*acc.length)
     · subst he;simp only [↓reduceIte,hr2_mem,show hr1.getMem _=hl0.getMem _ from rfl,hl0_mem];rfl
     · rw [if_neg he,if_neg he,hr2_mem,show hr1.getMem a=hl0.getMem a from rfl,hl0_mem,if_neg he]
    have hr3_s8:hr3.getReg .x24=W64 flB.toNat:=hr2_boot.2.2.2.2.1.trans h7_s8
    have hr3_sp:hr3.getReg .x2=W64 VM_DATA_BASE:=hr2_boot.1.trans h7_inv.sp
    have hr3_s0:hr3.getReg .x8=VM_UOPS+W64 (8*acc.length):=hr2_boot.2.1.trans h7_inv.s0
    have hr3_s1:hr3.getReg .x9=VM_UOPS+W64 (8*N_UOPS):=hr2_boot.2.2.1.trans h7_inv.s1
    have hr3_a0_t8:(hr3.getReg .x14).truncate 8=(W64 rd8).truncate 8:=hr2_a0_t8
    have hr3_bs:BitStAt hr3 st2 :=
     { posLe:=hr2_bs.posLe,bsEq:=hr2_bs.bsEq,bufLt:=hr2_bs.bufLt,remLe:=hr2_bs.remLe,
       s2:=hr2_bs.s2,s3:=hr2_bs.s3,s4:=hr2_bs.s4 }
    have hr3_blob:BlobAt hr3 :=
     h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hr3_mem,if_neg hne])
    have hdo_rs1_st:∀ {hs:MachineState} {sts:BitSt} {val:Nat},
        hs.pc=PC_L_RS1_ST ->
        (hs.getReg .x14).truncate 8=(W64 val).truncate 8 ->
        hs.getReg .x24=W64 flB.toNat ->
        hs.getReg .x2=W64 VM_DATA_BASE ->
        hs.getReg .x8=VM_UOPS+W64 (8*acc.length) ->
        hs.getReg .x9=VM_UOPS+W64 (8*N_UOPS) ->
        BitStAt hs sts ->
        (∀ a,hs.getMem a=if a=VM_UOPS+W64 (8*acc.length) then w1 else h7.getMem a) ->
        ∃ hl3,Steps emuKeygenImage hs 1 1 hl3 /\ hl3.pc=PC_L_RS2 /\
         hl3.getReg .x24=W64 flB.toNat /\
         hl3.getReg .x2=W64 VM_DATA_BASE /\
         hl3.getReg .x8=VM_UOPS+W64 (8*acc.length) /\
         hl3.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
         BitStAt hl3 sts /\
         (∀ a,hl3.getMem a =
          if a=VM_UOPS+W64 (8*acc.length)
          then replaceByte w1 2 ((W64 val).truncate 8) else h7.getMem a):=by
     intro hs sts val hspc hsa0 hss8 hssp hss0 hss1 hsbs hsmem
     have hobl:b_lit_rs1_st.res.obligs hs:=by
      simp only [Result.obligs,b_lit_rs1_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hss0]
      exact ⟨hslot.2.2.2.2.2,hslot.2.2.1⟩
     have st_s:=vmBlk b_lit_rs1_st (by dc) hs hspc hobl
     set hl3:=b_lit_rs1_st.res.toState hs
     refine ⟨hl3,Steps.of_eq st_s (by dsimp only [b_lit_rs1_st.res]) (by dsimp only [b_lit_rs1_st.res]),
      rfl,hss8,hssp,hss0,hss1,
      { posLe:=hsbs.posLe,bsEq:=hsbs.bsEq,bufLt:=hsbs.bufLt,remLe:=hsbs.remLe,
        s2:=hsbs.s2,s3:=hsbs.s3,s4:=hsbs.s4 },fun a => ?_⟩
     simp only [hl3,Result.toState_getMem,b_lit_rs1_st.res,memEval,Addr.eval,E.eval,
      BinOp.eval,StoreKind.merge,hss0,hsa0,BVZ]
     by_cases he:a=VM_UOPS+W64 (8*acc.length)
     · subst he;simp only [↓reduceIte,hsmem]
     · rw [if_neg he,if_neg he,hsmem,if_neg he]
    by_cases hf4:(flB.toNat &&& 2) ≠ 0
    · have hf4b:(flB.toNat &&& 2 != 0)=true:=bne_iff_ne.mpr hf4
      simp only [hf4b,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hrs1_call
      obtain ⟨rfl,rfl⟩:=hrs1_call
      have hr3_pc:hr3.pc=PC_L_RS1_ST:=by
       simp only [hr3,Result.toState_pc,b_lit_rd_st.res,E.eval,BinOp.eval,CmpOp.eval]
       simp only [hr2_boot.2.2.2.2.1.trans h7_s8,shcopy flB,decide_eq_true hf4];dc
      obtain ⟨hl3,st_rs1st,hl3_pc,hl3_s8,hl3_sp,hl3_s0,hl3_s1,hl3_bs,hl3_mem⟩ :=
       hdo_rs1_st hr3_pc hr3_a0_t8 hr3_s8 hr3_sp hr3_s0 hr3_s1 hr3_bs hr3_mem
      exact ⟨hl3,1+krd+3+1,by om,
       Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_rs1st)
        (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res])
        (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res]),
       hl3_pc,hrd_lt,hrd_lt,hl3_s8,hl3_sp,hl3_s0,hl3_s1,hl3_bs,hl3_mem⟩
    · have hf4b:(flB.toNat &&& 2 != 0)=false:=by rw [show (flB.toNat &&& 2)=0 by om];rfl
      simp only [hf4b,Bool.false_eq_true,↓reduceIte] at hrs1_call
      have hr3_pc:hr3.pc=PC_L_RS1_CHK:=by
       simp only [hr3,Result.toState_pc,b_lit_rd_st.res,E.eval,BinOp.eval,CmpOp.eval]
       simp only [hr2_boot.2.2.2.2.1.trans h7_s8,shcopy flB,decide_eq_false hf4];dc
      have st_b1:=vmBlk b_lit_rs1_b1 (by dc) hr3 hr3_pc trivial
      have htest:hr3.getReg .x5=W64 flB.toNat <<< ((62#64:Word).toNat % 64):=by
       change (hr2.getReg .x24 <<< ((62#64:Word).toNat % 64))=_
       rw [hr2_boot.2.2.2.2.1.trans h7_s8]
      set hr4:=b_lit_rs1_b1.res.toState hr3
      by_cases hf2:(flB.toNat &&& 1) ≠ 0
      · have hf2b:(flB.toNat &&& 1 != 0)=true:=bne_iff_ne.mpr hf2
        simp only [hf2b,↓reduceIte] at hrs1_call
        have hr4_pc:hr4.pc=PV 33:=by
         simp only [hr4,Result.toState_pc,b_lit_rs1_b1.res,E.eval,BinOp.eval,CmpOp.eval]
         simp only [htest,shzero flB hf4,decide_eq_false hf2];dc
        have st_r1c:=vmBlk b_lit_rs1_call (by dc) hr4 hr4_pc trivial
        set hr5:=b_lit_rs1_call.res.toState hr4
        have hr5_bs:BitStAt hr5 st2 :=
         { posLe:=hr3_bs.posLe,bsEq:=hr3_bs.bsEq,bufLt:=hr3_bs.bufLt,remLe:=hr3_bs.remLe,
           s2:=hr3_bs.s2,s3:=hr3_bs.s3,s4:=hr3_bs.s4 }
        obtain ⟨hr6,kr1,hkr1,st_r1,hr6_pc,hr6_a0,hrs1_lt,hr6_bs,hr6_boot,hr6_mem⟩ :=
         step_huff_reg (retpc:=PV 34) (hr3_blob.of_mem_eq (h':=hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl hr3_sp rfl (by dc)
        have hr6_a0_t8:(hr6.getReg .x14).truncate 8=(W64 rs1_8).truncate 8:=hr6_a0
        obtain ⟨hl3,st_rs1st,hl3_pc,hl3_s8,hl3_sp,hl3_s0,hl3_s1,hl3_bs,hl3_mem⟩ :=
         hdo_rs1_st hr6_pc hr6_a0_t8 (hr6_boot.2.2.2.2.1.trans hr3_s8) (hr6_boot.1.trans hr3_sp)
          (hr6_boot.2.1.trans hr3_s0) (hr6_boot.2.2.1.trans hr3_s1) hr6_bs (fun a => (hr6_mem a).trans (hr3_mem a))
        exact ⟨hl3,1+krd+3+1+1+kr1+1,by om,
         Steps.of_eq ((((((st_rdc.trans st_rd).trans st_rdst).trans st_b1).trans st_r1c).trans st_r1).trans st_rs1st)
          (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res,b_lit_rs1_b1.res,b_lit_rs1_call.res])
          (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res,b_lit_rs1_b1.res,b_lit_rs1_call.res]),
         hl3_pc,hrd_lt,hrs1_lt,hl3_s8,hl3_sp,hl3_s0,hl3_s1,hl3_bs,hl3_mem⟩
      · have hf2b:(flB.toNat &&& 1 != 0)=false:=by rw [show (flB.toNat &&& 1)=0 by om];rfl
        simp only [hf2b,Bool.false_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl,rfl⟩:=hrs1_call
        have hr4_pc:hr4.pc=PC_L_RS2:=by
         simp only [hr4,Result.toState_pc,b_lit_rs1_b1.res,E.eval,BinOp.eval,CmpOp.eval]
         have hf2_0:(flB.toNat &&& 1)=0:=by om
         simp only [htest,shzero flB hf4,decide_eq_true hf2_0];dc
        have hnoop:replaceByte w1 2 ((W64 0).truncate 8)=w1:=by
         apply replaceByte_zero_noop w1 2 (by dc)
         rw [extractByte_replaceByte_ne w0 1 2 _ (by dc) (by dc) (by dc),
             extractByte_replaceByte_ne 0#64 0 2 _ (by dc) (by dc) (by dc)];rfl
        exact ⟨hr4,1+krd+3+1,by om,
         Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_b1)
          (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res,b_lit_rs1_b1.res])
          (by dsimp only [b_lit_rd_call.res,b_lit_rd_st.res,b_lit_rs1_b1.res]),
         hr4_pc,hrd_lt,by dc,hr3_s8,hr3_sp,hr3_s0,hr3_s1,
         { posLe:=hr3_bs.posLe,bsEq:=hr3_bs.bsEq,bufLt:=hr3_bs.bufLt,remLe:=hr3_bs.remLe,
           s2:=hr3_bs.s2,s3:=hr3_bs.s3,s4:=hr3_bs.s4 },
         fun a => by rw [show hr4.getMem a=hr3.getMem a from rfl,hr3_mem,hnoop]⟩
  · have hf1_0:(flB.toNat &&& 32)=0:=by om
    have hf1b:(flB.toNat &&& 32 != 0)=false:=by simp [hf1_0]
    simp only [hf1b,Bool.false_eq_true,↓reduceIte,Bool.false_and,Option.some.injEq,Prod.mk.injEq] at hrd_call hrs1_call
    obtain ⟨rfl,rfl⟩:=hrd_call
    have hl0_pc:hl0.pc=PV 30:=by
     simp only [hl0,Result.toState_pc,b_lit_op.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [h7_s8,byte_flag_eq0 flB.toNat flB.isLt 32 (by dc),decide_eq_true hf1_0];dc
    have hnoop1:replaceByte w0 1 ((W64 0).truncate 8)=w0:=by
     apply replaceByte_zero_noop w0 1 (by dc)
     rw [extractByte_replaceByte_ne 0#64 0 1 _ (by dc) (by dc) (by dc)];rfl
    have hf4:¬(flB.toNat &&& 2) ≠ 0:=not_not.mpr (hflags hf1_0)
    have st_skip:=vmBlk b_lit_skip (by dc) hl0 hl0_pc trivial
    set hskip:=b_lit_skip.res.toState hl0
    have hskip_pc:hskip.pc=PC_L_RS1_CHK:=by
     simp only [hskip,Result.toState_pc,b_lit_skip.res,E.eval,BinOp.eval,CmpOp.eval]
     have h0_s8:hl0.getReg .x24=W64 flB.toNat:=h7_s8
     simp only [h0_s8,shcopy flB,decide_eq_false hf4];dc
    have htest:hskip.getReg .x5=W64 flB.toNat <<< ((62#64:Word).toNat % 64):=by
     change h7.getReg .x24 <<< ((62#64:Word).toNat % 64)=_
     rw [h7_s8]
    have st_b1:=st_skip.trans (vmBlk b_lit_rs1_b1 (by dc) hskip hskip_pc trivial)
    set hr4:=b_lit_rs1_b1.res.toState hskip
    by_cases hf2:(flB.toNat &&& 1) ≠ 0
    · have hf2b:(flB.toNat &&& 1 != 0)=true:=bne_iff_ne.mpr hf2
      simp only [hf2b,↓reduceIte] at hrs1_call
      have hr4_pc:hr4.pc=PV 33:=by
       simp only [hr4,Result.toState_pc,b_lit_rs1_b1.res,E.eval,BinOp.eval,CmpOp.eval]
       have h0_s8:hl0.getReg .x24=W64 flB.toNat:=h7_s8
       simp only [htest,shzero flB hf4,decide_eq_false hf2];dc
      have st_r1c:=vmBlk b_lit_rs1_call (by dc) hr4 hr4_pc trivial
      set hr5:=b_lit_rs1_call.res.toState hr4
      have hr5_bs:BitStAt hr5 st1 :=
       { posLe:=h7_inv.bs.posLe,bsEq:=h7_inv.bs.bsEq,bufLt:=h7_inv.bs.bufLt,remLe:=h7_inv.bs.remLe,
         s2:=h7_inv.bs.s2,s3:=h7_inv.bs.s3,s4:=h7_inv.bs.s4 }
      obtain ⟨hr6,kr1,hkr1,st_r1,hr6_pc,hr6_a0,hrs1_lt,hr6_bs,hr6_boot,hr6_mem⟩ :=
       step_huff_reg (retpc:=PV 34) (hl0_blob.of_mem_eq (h':=hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl h7_inv.sp rfl (by dc)
      have hr6_a0_t8:(hr6.getReg .x14).truncate 8=(W64 rs1_8).truncate 8:=hr6_a0
      have hobl:b_lit_rs1_st.res.obligs hr6:=by
       simp only [Result.obligs,b_lit_rs1_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
        hr6_boot.2.1.trans h7_inv.s0]
       exact ⟨hslot.2.2.2.2.2,hslot.2.2.1⟩
      have st_rs1st:=vmBlk b_lit_rs1_st (by dc) hr6 hr6_pc hobl
      set hl3:=b_lit_rs1_st.res.toState hr6
      refine ⟨hl3,3+1+kr1+1,by om,
       Steps.of_eq (((st_b1.trans st_r1c).trans st_r1).trans st_rs1st)
        (by dsimp only [b_lit_skip.res,b_lit_rs1_b1.res,b_lit_rs1_call.res,b_lit_rs1_st.res])
        (by dsimp only [b_lit_skip.res,b_lit_rs1_b1.res,b_lit_rs1_call.res,b_lit_rs1_st.res]),
       rfl,by dc,hrs1_lt,
       hr6_boot.2.2.2.2.1.trans h7_s8,hr6_boot.1.trans h7_inv.sp,
       hr6_boot.2.1.trans h7_inv.s0,hr6_boot.2.2.1.trans h7_inv.s1,
       { posLe:=hr6_bs.posLe,bsEq:=hr6_bs.bsEq,bufLt:=hr6_bs.bufLt,remLe:=hr6_bs.remLe,
         s2:=hr6_bs.s2,s3:=hr6_bs.s3,s4:=hr6_bs.s4 },fun a => ?_⟩
      simp only [hl3,Result.toState_getMem,b_lit_rs1_st.res,memEval,Addr.eval,E.eval,
       BinOp.eval,StoreKind.merge,hr6_boot.2.1.trans h7_inv.s0,hr6_a0_t8,BVZ]
      by_cases he:a=VM_UOPS+W64 (8*acc.length)
      · subst he;simp only [↓reduceIte,hr6_mem,show hr5.getMem _=hl0.getMem _ from rfl,hl0_mem,hnoop1]
      · rw [if_neg he,if_neg he,hr6_mem,show hr5.getMem a=hl0.getMem a from rfl,hl0_mem,if_neg he]
    · have hf2b:(flB.toNat &&& 1 != 0)=false:=by rw [show (flB.toNat &&& 1)=0 by om];rfl
      simp only [hf2b,Bool.false_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hrs1_call
      obtain ⟨rfl,rfl⟩:=hrs1_call
      have hr4_pc:hr4.pc=PC_L_RS2:=by
       simp only [hr4,Result.toState_pc,b_lit_rs1_b1.res,E.eval,BinOp.eval,CmpOp.eval]
       have hf2_0:(flB.toNat &&& 1)=0:=by om
       have h0_s8:hl0.getReg .x24=W64 flB.toNat:=h7_s8
       simp only [htest,shzero flB hf4,decide_eq_true hf2_0];dc
      have hnoop2:replaceByte (replaceByte w0 1 ((W64 0).truncate 8)) 2 ((W64 0).truncate 8)=w0:=by
       rw [hnoop1]
       apply replaceByte_zero_noop w0 2 (by dc)
       rw [extractByte_replaceByte_ne 0#64 0 2 _ (by dc) (by dc) (by dc)];rfl
      exact ⟨hr4,3,by dc,
       Steps.of_eq st_b1 (by dsimp only [b_lit_skip.res,b_lit_rs1_b1.res]) (by dsimp only [b_lit_skip.res,b_lit_rs1_b1.res]),
       hr4_pc,by dc,by dc,h7_s8,h7_inv.sp,h7_inv.s0,h7_inv.s1,
       { posLe:=h7_inv.bs.posLe,bsEq:=h7_inv.bs.bsEq,bufLt:=h7_inv.bs.bufLt,remLe:=h7_inv.bs.remLe,
         s2:=h7_inv.bs.s2,s3:=h7_inv.bs.s3,s4:=h7_inv.bs.s4 },
       fun a => by rw [show hr4.getMem a=hl0.getMem a from rfl,hl0_mem,hnoop2]⟩
 obtain ⟨hl3,k12,hk12,st_l12,hl3_pc,hrd_lt,hrs1_lt,hl3_s8,hl3_sp,hl3_s0,hl3_s1,hl3_bs,hl3_mem⟩:=hreach_rs2_entry
 set w12:=replaceByte (replaceByte w0 1 ((W64 rd8).truncate 8)) 2 ((W64 rs1_8).truncate 8)
 have st_rs2chk:=vmBlk b_lit_rs2_chk (by dc) hl3 hl3_pc trivial
 set hl4:=b_lit_rs2_chk.res.toState hl3
 have hl4_blob:BlobAt hl4:=h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl4.getMem a=hl3.getMem a from rfl,hl3_mem,if_neg hne])
 have hreach_imm_entry :
     ∃ hl5 k3,k3 ≤ 170 /\ Steps emuKeygenImage hl4 k3 k3 hl5 /\
     hl5.pc=PC_L_IMM /\ rs2_8 < 256 /\
     hl5.getReg .x24=W64 flB.toNat /\
     hl5.getReg .x2=W64 VM_DATA_BASE /\
     hl5.getReg .x8=VM_UOPS+W64 (8*acc.length) /\
     hl5.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
     BitStAt hl5 st4 /\
     (∀ a,hl5.getMem a =
      if a=VM_UOPS+W64 (8*acc.length)
      then replaceByte w12 3 ((W64 rs2_8).truncate 8)
      else h7.getMem a):=by
  by_cases hf8:(flB.toNat &&& 64) ≠ 0
  · have hf8b:(flB.toNat &&& 64 != 0)=true:=bne_iff_ne.mpr hf8
    simp only [hf8b,↓reduceIte] at hrs2_call
    have hl4_pc:hl4.pc=PV 37:=by
     simp only [hl4,Result.toState_pc,b_lit_rs2_chk.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [hl3_s8,byte_flag_eq0 flB.toNat flB.isLt 64 (by dc),decide_eq_false hf8];dc
    have st_r2c:=vmBlk b_lit_rs2_call (by dc) hl4 hl4_pc trivial
    set hr1:=b_lit_rs2_call.res.toState hl4
    have hr1_bs:BitStAt hr1 st3 :=
     { posLe:=hl3_bs.posLe,bsEq:=hl3_bs.bsEq,bufLt:=hl3_bs.bufLt,remLe:=hl3_bs.remLe,
       s2:=hl3_bs.s2,s3:=hl3_bs.s3,s4:=hl3_bs.s4 }
    obtain ⟨hr2,kr2,hkr2,st_r2,hr2_pc,hr2_a0,hrs2_lt,hr2_bs,hr2_boot,hr2_mem⟩ :=
     step_huff_reg (retpc:=PV 38) (hl4_blob.of_mem_eq (h':=hr1) (fun _ => rfl)) hr1_bs hrs2_call rfl hl3_sp rfl (by dc)
    have hr2_a0_t8:(hr2.getReg .x14).truncate 8=(W64 rs2_8).truncate 8:=hr2_a0
    have hobl:b_lit_rs2_st.res.obligs hr2:=by
     simp only [Result.obligs,b_lit_rs2_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      hr2_boot.2.1.trans hl3_s0]
     exact ⟨hslot.2.2.2.2.2,hslot.2.2.2.1⟩
    have st_r2st:=vmBlk b_lit_rs2_st (by dc) hr2 hr2_pc hobl
    set hl5:=b_lit_rs2_st.res.toState hr2
    refine ⟨hl5,1+kr2+1,by om,
     Steps.of_eq ((st_r2c.trans st_r2).trans st_r2st)
      (by dsimp only [b_lit_rs2_call.res,b_lit_rs2_st.res])
      (by dsimp only [b_lit_rs2_call.res,b_lit_rs2_st.res]),
     rfl,hrs2_lt,
     hr2_boot.2.2.2.2.1.trans hl3_s8,hr2_boot.1.trans hl3_sp,
     hr2_boot.2.1.trans hl3_s0,hr2_boot.2.2.1.trans hl3_s1,
     { posLe:=hr2_bs.posLe,bsEq:=hr2_bs.bsEq,bufLt:=hr2_bs.bufLt,remLe:=hr2_bs.remLe,
       s2:=hr2_bs.s2,s3:=hr2_bs.s3,s4:=hr2_bs.s4 },fun a => ?_⟩
    simp only [hl5,Result.toState_getMem,b_lit_rs2_st.res,memEval,Addr.eval,E.eval,
     BinOp.eval,StoreKind.merge,hr2_boot.2.1.trans hl3_s0,hr2_a0_t8,BVZ]
    by_cases he:a=VM_UOPS+W64 (8*acc.length)
    · subst he;simp only [↓reduceIte,hr2_mem,show hr1.getMem _=hl4.getMem _ from rfl,show hl4.getMem _=hl3.getMem _ from rfl,hl3_mem]
    · rw [if_neg he,if_neg he,hr2_mem,show hr1.getMem a=hl4.getMem a from rfl,show hl4.getMem a=hl3.getMem a from rfl,hl3_mem,if_neg he]
  · have hf8b:(flB.toNat &&& 64 != 0)=false:=by rw [show (flB.toNat &&& 64)=0 by om];rfl
    simp only [hf8b,Bool.false_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hrs2_call
    obtain ⟨rfl,rfl⟩:=hrs2_call
    have hl4_pc:hl4.pc=PC_L_IMM:=by
     simp only [hl4,Result.toState_pc,b_lit_rs2_chk.res,E.eval,BinOp.eval,CmpOp.eval]
     have hf8_0:(flB.toNat &&& 64)=0:=by om
     simp only [hl3_s8,byte_flag_eq0 flB.toNat flB.isLt 64 (by dc),decide_eq_true hf8_0];dc
    have hnoop3:replaceByte w12 3 ((W64 0).truncate 8)=w12:=by
     apply replaceByte_zero_noop w12 3 (by dc)
     rw [extractByte_replaceByte_ne _ 2 3 _ (by dc) (by dc) (by dc),
         extractByte_replaceByte_ne _ 1 3 _ (by dc) (by dc) (by dc),
         extractByte_replaceByte_ne _ 0 3 _ (by dc) (by dc) (by dc)];rfl
    exact ⟨hl4,0,by dc,Steps.refl hl4,hl4_pc,by dc,
     hl3_s8,hl3_sp,hl3_s0,hl3_s1,
     { posLe:=hl3_bs.posLe,bsEq:=hl3_bs.bsEq,bufLt:=hl3_bs.bufLt,remLe:=hl3_bs.remLe,
       s2:=hl3_bs.s2,s3:=hl3_bs.s3,s4:=hl3_bs.s4 },
     fun a => by rw [show hl4.getMem a=hl3.getMem a from rfl,hl3_mem,hnoop3]⟩
 obtain ⟨hl5,k3,hk3,st_l3,hl5_pc,hrs2_lt,hl5_s8,hl5_sp,hl5_s0,hl5_s1,hl5_bs,hl5_mem⟩:=hreach_imm_entry
 set w123:=replaceByte w12 3 ((W64 rs2_8).truncate 8)
 have hw_pack:replaceWord32 w123 1 (imm.truncate 32)=uop :=
  replace_bytes_word_eq_packUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
 have st_immchk0:=vmBlk b_lit_imm_chk0 (by dc) hl5 hl5_pc trivial
 set hl6:=b_lit_imm_chk0.res.toState hl5
 have hl6_blob:BlobAt hl6:=h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl6.getMem a=hl5.getMem a from rfl,hl5_mem,if_neg hne])
 have hreach_next :
     ∃ hl7 k4,k4 ≤ 465 /\ Steps emuKeygenImage hl6 k4 k4 hl7 /\
     hl7.pc=PC_L_NEXT /\
     hl7.getReg .x2=W64 VM_DATA_BASE /\
     hl7.getReg .x8=VM_UOPS+W64 (8*acc.length) /\
     hl7.getReg .x9=VM_UOPS+W64 (8*N_UOPS) /\
     BitStAt hl7 st5 /\
     (∀ a,hl7.getMem a=if a=VM_UOPS+W64 (8*acc.length) then uop else h7.getMem a):=by
  by_cases hf16:(flB.toNat &&& 28)=0
  · have hf16b:(flB.toNat &&& 28 == 0)=true:=beq_iff_eq.mpr hf16
    simp only [hf16b,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at himm_call
    obtain ⟨rfl,rfl⟩:=himm_call
    have hl6_pc:hl6.pc=PC_L_NEXT:=by
     simp only [hl6,Result.toState_pc,b_lit_imm_chk0.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [hl5_s8,byte_flag_14_eq0 flB,decide_eq_true hf16];dc
    have hw123_eq_uop:w123=uop:=by
     rw [← hw_pack]
     symm;apply replaceWord32_1_zero_noop w123
     rw [extractWord32_1_replaceByte_lo _ 3 _ (by dc),
         extractWord32_1_replaceByte_lo _ 2 _ (by dc),
         extractWord32_1_replaceByte_lo _ 1 _ (by dc),
         extractWord32_1_replaceByte_lo _ 0 _ (by dc)];rfl
    exact ⟨hl6,0,by dc,Steps.refl hl6,hl6_pc,hl5_sp,hl5_s0,hl5_s1,
     { posLe:=hl5_bs.posLe,bsEq:=hl5_bs.bsEq,bufLt:=hl5_bs.bufLt,remLe:=hl5_bs.remLe,
       s2:=hl5_bs.s2,s3:=hl5_bs.s3,s4:=hl5_bs.s4 },
     fun a => by rw [show hl6.getMem a=hl5.getMem a from rfl,hl5_mem,hw123_eq_uop]⟩
  · have hf16b:(flB.toNat &&& 28 == 0)=false:=beq_false_of_ne hf16
    simp only [hf16b,Bool.false_eq_true,↓reduceIte] at himm_call
    cases himv:vmImmediate vmTImm st4 with
    | none => rw [himv] at himm_call;cases himm_call
    | some pimv =>
     rcases pimv with ⟨imm0,st7⟩
     rw [himv] at himm_call
     simp only [Bind.bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at himm_call
     obtain ⟨rfl,rfl⟩:=himm_call
     have hl6_pc:hl6.pc=PV 41:=by
      simp only [hl6,Result.toState_pc,b_lit_imm_chk0.res,E.eval,BinOp.eval,CmpOp.eval]
      simp only [hl5_s8,byte_flag_14_eq0 flB,decide_eq_false hf16];dc
     have hl6_bs:BitStAt hl6 st4 :=
      { posLe:=hl5_bs.posLe,bsEq:=hl5_bs.bsEq,bufLt:=hl5_bs.bufLt,remLe:=hl5_bs.remLe,
        s2:=hl5_bs.s2,s3:=hl5_bs.s3,s4:=hl5_bs.s4 }
     have hl6_s8:hl6.getReg .x24=W64 (flB.toNat &&& 28):=by
      change (hl5.getReg .x24 &&& 28#64)=_
      rw [hl5_s8];exact byte_and_14 flB
     obtain ⟨hi1,ki1,hki1,st_i1,hi1_pc,hi1_a0,hi1_sp,hi1_s0,hi1_s1,hi1_bs,hi1_mem⟩ :=
      step_boot_imm hl6_pc hl6_blob hl6_bs hl6_s8 hl5_sp hl5_s0 hl5_s1 himv
     have hobl_st:b_lit_imm_st.res.obligs hi1:=by
      simp only [Result.obligs,b_lit_imm_st.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
       hi1_s0,BVZ]
      exact ⟨hslot.2.2.2.2.2,hslot.2.2.2.2.1⟩
     have st_ist:=vmBlk b_lit_imm_st (by dc) hi1 hi1_pc hobl_st
     set hi2:=b_lit_imm_st.res.toState hi1
     refine ⟨hi2,ki1+1,by om,
      Steps.of_eq (st_i1.trans st_ist)
       (by dsimp only [b_lit_imm_st.res]) (by dsimp only [b_lit_imm_st.res]),
      rfl,hi1_sp,hi1_s0,hi1_s1,
      { posLe:=hi1_bs.posLe,bsEq:=hi1_bs.bsEq,bufLt:=hi1_bs.bufLt,remLe:=hi1_bs.remLe,
        s2:=hi1_bs.s2,s3:=hi1_bs.s3,s4:=hi1_bs.s4 },fun a => ?_⟩
     simp only [hi2,Result.toState_getMem,b_lit_imm_st.res,memEval,Addr.eval,E.eval,
      BinOp.eval,StoreKind.merge,hi1_s0,hi1_a0,BVZ]
     by_cases he:a=VM_UOPS+W64 (8*acc.length)
     · subst he;simp only [↓reduceIte,hi1_mem,show hl6.getMem _=hl5.getMem _ from rfl,hl5_mem];exact hw_pack
     · rw [if_neg he,if_neg he,hi1_mem,show hl6.getMem a=hl5.getMem a from rfl,hl5_mem,if_neg he]
 obtain ⟨hl7,k4,hk4,st_l4,hl7_pc,hl7_sp,hl7_s0,hl7_s1,hl7_bs,hl7_mem⟩:=hreach_next
 have st_end:=vmBlk b_lit_next (by dc) hl7 hl7_pc trivial
 set hl8:=b_lit_next.res.toState hl7
 have hl8_mem:∀ a,hl8.getMem a=hl7.getMem a:=fun _ => rfl
 have hl8_s0:hl8.getReg .x8=VM_UOPS+W64 (8*(uop :: acc).length):=by
  change hl7.getReg .x8+8#64=_
  rw [hl7_s0];simp only [List.length_cons]
  apply BVE
  simp only [VM_UOPS,N_UOPS,BVA,BVO] at hacc_lt ⊢;om
 have st_all:=(((((st_lop.trans st_l12).trans st_rs2chk).trans st_l3).trans st_immchk0).trans st_l4).trans st_end
 refine ⟨hl8,3+k12+2+k3+2+k4+2,by om,
  Steps.of_eq st_all
   (by dsimp only [b_lit_op.res,b_lit_rs2_chk.res,b_lit_imm_chk0.res,b_lit_next.res])
   (by dsimp only [b_lit_op.res,b_lit_rs2_chk.res,b_lit_imm_chk0.res,b_lit_next.res]),
  rfl,rfl,?_⟩
 exact {
  lenLe:=by simp;om
  sp:=hl7_sp,s0:=hl8_s0,s1:=hl7_s1
  bs:={ posLe:=hl7_bs.posLe,bsEq:=hl7_bs.bsEq,bufLt:=hl7_bs.bufLt,remLe:=hl7_bs.remLe,
          s2:=hl7_bs.s2,s3:=hl7_bs.s3,s4:=hl7_bs.s4 }
  blob:=h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem,hl7_mem,if_neg hne])
  uops:=fun i hi => by
   simp only [List.length_cons] at hi
   simp only [List.reverse_cons]
   by_cases hilt:i < acc.length
   · rw [List.getElem_append_left (by rw [List.length_reverse];exact hilt),
         hl8_mem,hl7_mem,if_neg (uops_slot_ne_earlier acc.length i hilt hacc_lt)]
     exact h7_inv.uops i hilt
   · have hieq:i=acc.length:=by om
     subst hieq
     rw [List.getElem_append_right (by rw [List.length_reverse])];simp [hl8_mem,hl7_mem]
  zeroTail:=fun i hge hilt => by
   simp only [List.length_cons] at hge
   rw [hl8_mem,hl7_mem,if_neg (uops_slot_ne_later acc.length i (by om) hilt)]
   exact h7_inv.zeroTail i (by om) hilt
  outM:=fun a ha => by
   rw [hl8_mem,hl7_mem,if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
   exact h7_inv.outM a ha }
private theorem lzCopyAux_dist_le:∀ bias dist len acc acc',
    0 < len -> lzCopyAux bias dist len acc=some acc' -> dist ≤ acc.length /\ acc'.length=acc.length+len
 | _,_,0,_,_,hlen,_ => by om
 | bias,dist,len+1,acc,acc',_,h => by
  unfold lzCopyAux at h
  cases hg:acc[dist - 1]? with
  | none => rw [hg] at h;cases h
  | some w =>
   rw [hg] at h;simp only [Bind.bind,Option.bind_some] at h
   have hlt:dist - 1 < acc.length:=(List.getElem?_eq_some_iff.mp hg).1
   cases len with
   | zero =>
    simp only [lzCopyAux,Option.some.injEq] at h;subst h;simp;om
   | succ k =>
    have ih:=lzCopyAux_dist_le bias dist (k+1) ((w+bias) :: acc) acc' (by om) h
    simp only [List.length_cons] at ih;om
set_option maxRecDepth 24000 in
private theorem step_boot_loop {h0:MachineState} :
    ∀ (rem fuel:Nat) {st:BitSt} {acc out:List Word} {h:MachineState},
     acc.length+rem=N_UOPS ->
     vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st acc=some out ->
     BootInv h h0 acc st ->
     h.pc=PC_BOOT_LOOP ->
     (rem=0 -> h.getReg .x21=PC_DECODE_LINK) ->
     ∃ h' k stf,k ≤ 1300*rem+1 /\ Steps emuKeygenImage h k k h' /\
      h'.pc=PC_BOOT_DONE /\ h'.getReg .x21=PC_DECODE_LINK /\ BootInv h' h0 out.reverse stf /\ out.length=N_UOPS /\ stf.pos=KG_BLOB_PAD:=by
 intro rem
 induction rem using Nat.strongRecOn with
 | ind rem ih =>
  intro fuel st acc out h hsum hdec hinv hpc hlink
  have st_chk:=vmBlk b_bl_chk (by dc) h hpc trivial
  set h1:=b_bl_chk.res.toState h
  cases rem with
  | zero =>
   simp only [vmDecodeAux] at hdec
   split at hdec
   case isFalse => contradiction
   rename_i hcheck
   injection hdec with hout
   subst out
   have hlen:acc.length=N_UOPS:=by om
   have h1_pc:h1.pc=PC_BOOT_DONE:=by
    simp only [h1,Result.toState_pc,b_bl_chk.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [hinv.s0,hinv.s1,hlen];dc
   exact ⟨h1,1,st,by dc,
    Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
    h1_pc,hlink rfl,
    { lenLe:=by simpa using hinv.lenLe,sp:=hinv.sp,
      s0:=by change h.getReg .x8=_;simpa using hinv.s0,s1:=hinv.s1,
      bs:={ posLe:=hinv.bs.posLe,bsEq:=hinv.bs.bsEq,bufLt:=hinv.bs.bufLt,remLe:=hinv.bs.remLe,
              s2:=hinv.bs.s2,s3:=hinv.bs.s3,s4:=hinv.bs.s4 },
      blob:=hinv.blob.of_mem_eq (h':=h1) (fun _ => rfl),
      uops:=fun i hi => by
       have hi':i < acc.length:=by simpa using hi
       change h.getMem _=_;simpa [List.reverse_reverse] using hinv.uops i hi',
      zeroTail:=fun i hge hilt => by
       change h.getMem _=_;exact hinv.zeroTail i (by simpa using hge) hilt,
      outM:=fun a ha => hinv.outM a ha },
    by simp [hlen,hcheck]⟩
  | succ rem =>
   cases fuel with
   | zero => simp [vmDecodeAux] at hdec
   | succ fuel =>
    unfold vmDecodeAux at hdec
    have hacc_lt:acc.length < N_UOPS:=by om
    have hult:BitVec.ult (VM_UOPS+W64 (8*acc.length))
        (VM_UOPS+W64 (8*N_UOPS))=true:=by
     simp only [BitVec.ult,VM_UOPS,N_UOPS,BVA,BVO,decide_eq_true_eq] at hacc_lt ⊢
     om
    have h1_pc:h1.pc=PV 4:=by
     simp only [h1,Result.toState_pc,b_bl_chk.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [hinv.s0,hinv.s1,hult];dc
    cases htag:huffDecMode true vmTTag st with
    | none => rw [htag] at hdec;cases hdec
    | some pt =>
     rcases pt with ⟨tid,st1⟩
     rw [htag] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
     cases hopB:vmTagInfo[2*tid]? with
     | none => rw [hopB] at hdec;cases hdec
     | some opB =>
      rw [hopB] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
      cases hflB:vmTagInfo[2*tid+1]? with
      | none => rw [hflB] at hdec;cases hdec
      | some flB =>
       rw [hflB] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
       have st_tag1:=vmBlk b_bl_tag (by dc) h1 h1_pc trivial
       set h2:=b_bl_tag.res.toState h1
       have h2_a0:h2.getReg .x10=W64 (VM_DATA_BASE+OFF_T_TAG):=by
        change h.getReg .x2=_
        rw [hinv.sp];dc
       have h2_bs:BitStAt h2 st :=
        { posLe:=hinv.bs.posLe,bsEq:=hinv.bs.bsEq,bufLt:=hinv.bs.bufLt,remLe:=hinv.bs.remLe,
          s2:=hinv.bs.s2,s3:=hinv.bs.s3,s4:=hinv.bs.s4 }
       obtain ⟨h3,ktag,hktag,st_tag2,h3_pc,h3_tid,htid_lt,h3_bs,h3_boot,h3_mem⟩ :=
        step_huff_dec true OFF_T_TAG MAX_HLEN (by rw [vmKgData_len];dc) (by dc)
         sumBytes_tTag (by intro _;rw [vmKgData_len];dc)
         (retpc:=PV 6) (hinv.blob.of_mem_eq (h':=h2) (fun _ => rfl)) h2_bs htag rfl h2_a0 rfl (by dc)
       have tidlt:tid < 63:=by
        have:=(List.getElem?_eq_some_iff.mp hflB).1
        rw [tagColumnLength] at this
        om
       obtain ⟨colOp,colFl⟩:=tagColumns ⟨tid,tidlt⟩
       change vmTagInfo[2*tid+1]?=vmKgData[OFF_TAG_INFO+tid]? at colFl
       let h5:=h3
       have h5_pc:h5.pc=PV 6:=h3_pc
       have h5_t0:h5.getReg .x13=W64 (VM_DATA_BASE - 175+tid):=h3_tid.1
       have h5_s9:h5.getReg .x25=opB.signExtend 64:=h3_tid.2.2 opB (colOp.symm.trans hopB)
       have hfl_pos:OFF_TAG_INFO+tid < vmKgData.length:=by
        rw [vmKgData_len];unfold OFF_TAG_INFO;om
       have hflB_eq:flB=vmKgData[OFF_TAG_INFO+tid]'hfl_pos :=
        ((List.getElem?_eq_some_iff.mp (colFl.symm.trans hflB)).2).symm
       have hf_lb_fl:fetch emuKeygenImage h5=some (.base (.LB .x24 .x13 280#12)):=by
        rw [vm_fetch_word 6 0x11868c03#32 (by dc) h5 h5_pc];rfl
       have h5_fl_addr:h5.getReg .x13+signExtend12 280#12=W64 (VM_DATA_BASE+(OFF_TAG_INFO+tid)):=by
        rw [h5_t0,show signExtend12 280#12=280#64 from by dc]
        apply BVE
        simp only [BVA,BVO,VM_DATA_BASE,OFF_TAG_INFO]
        om
       have hv_lb_fl:accessValid (h5.getReg .x13+signExtend12 280#12) 1=true:=by
        rw [h5_fl_addr];exact blob_addr_valid _ hfl_pos
       have st_fl:=Steps.of_lb hf_lb_fl hv_lb_fl
       set h6:=(h5.setReg .x24 ((h5.getByte (h5.getReg .x13+signExtend12 280#12)).signExtend 64)).setPC (h5.pc+4#64)
       have h6_pc:h6.pc=PV 7:=by change h5.pc+4#64=PV 7;rw [h5_pc];dc
       have h6_s8:h6.getReg .x24=flB.signExtend 64:=by
        have hg:h6.getReg .x24=(h5.getByte (h5.getReg .x13+signExtend12 280#12)).signExtend 64:=by
         simp [h6,MGR,MachineState.getReg_setReg_eq]
        rw [hg,h5_fl_addr]
        have hgetb:h5.getByte (W64 (VM_DATA_BASE+(OFF_TAG_INFO+tid)))=flB:=by
         rw [hflB_eq];exact (hinv.blob.of_mem_eq (h':=h5) h3_mem) _ hfl_pos
        rw [hgetb]
       have h6_s9:h6.getReg .x25=opB.signExtend 64:=by
        simpa [h6,MachineState.setPC,MachineState.setReg,MachineState.getReg] using h5_s9
       have st_lzc:=vmBlk b_bl_lz_chk (by dc) h6 h6_pc trivial
       set h7:=b_bl_lz_chk.res.toState h6
       have h7_inv:BootInv h7 h0 acc st1 :=
        { lenLe:=hinv.lenLe,
          sp:=h3_boot.1.trans hinv.sp,
          s0:=h3_boot.2.1.trans hinv.s0,s1:=h3_boot.2.2.1.trans hinv.s1,
          bs:={ posLe:=h3_bs.posLe,bsEq:=h3_bs.bsEq,bufLt:=h3_bs.bufLt,remLe:=h3_bs.remLe,
                  s2:=h3_bs.s2,s3:=h3_bs.s3,s4:=h3_bs.s4 },
          blob:=hinv.blob.of_mem_eq (h':=h7) h3_mem,
          uops:=fun i hi => (h3_mem _).trans (hinv.uops i hi),
          zeroTail:=fun i hge hilt => (h3_mem _).trans (hinv.zeroTail i hge hilt),
          outM:=fun a ha => (h3_mem a).trans (hinv.outM a ha) }
       have st_pre:Steps emuKeygenImage h (1+2+ktag+1+1) (1+2+ktag+1+1) h7 :=
        Steps.of_eq ((((st_chk.trans st_tag1).trans st_tag2).trans st_fl).trans st_lzc)
         (by dsimp only [b_bl_chk.res,b_bl_tag.res,b_bl_lz_chk.res])
         (by dsimp only [b_bl_chk.res,b_bl_tag.res,b_bl_lz_chk.res])
       by_cases hlz:(flB.toNat &&& 128) ≠ 0
       · have hlzb:((flB.toNat &&& 128) != 0)=true:=bne_iff_ne.mpr hlz
         simp only [hlzb,↓reduceIte] at hdec
         by_cases hbad:(flB.toNat &&& 15) == 0 \/ (lzLen opB.toNat tid) == 0 \/ (lzLen opB.toNat tid) > rem+1
         · rw [if_pos hbad] at hdec;cases hdec
         · rw [if_neg hbad] at hdec
           have hdb_pos:0 < (flB.toNat &&& 15):=by
            have:(flB.toNat &&& 15) ≠ 0:=fun h0 => hbad (Or.inl (beq_iff_eq.mpr h0));om
           have hdb_lt:(flB.toNat &&& 15) < 16:=by
            have:=Nat.and_le_right (n:=flB.toNat) (m:=15);om
           have hln_pos:0 < (lzLen opB.toNat tid):=by
            have:(lzLen opB.toNat tid) ≠ 0:=fun h0 => hbad (Or.inr (Or.inl (beq_iff_eq.mpr h0)));om
           have hln_le:(lzLen opB.toNat tid) ≤ rem+1:=by
            have:¬ ((lzLen opB.toNat tid) > rem+1):=fun hgt => hbad (Or.inr (Or.inr hgt));om
           cases hrb:readBits (flB.toNat &&& 15) st1 with
           | none => rw [hrb] at hdec;cases hdec
           | some prb =>
            rcases prb with ⟨d0,st2⟩
            rw [hrb] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
            cases hlzc:lzCopyAux (lzBias opB.toNat flB.toNat) (d0+1) (lzLen opB.toNat tid) acc with
            | none => rw [hlzc] at hdec;cases hdec
            | some acc' =>
             rw [hlzc] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
             have ⟨hd_le,hacc'_len⟩:=lzCopyAux_dist_le (lzBias opB.toNat flB.toNat) (d0+1) (lzLen opB.toNat tid) acc acc' hln_pos hlzc
             have h7_pc:h7.pc=PV 8:=by
              simp only [h7,Result.toState_pc,b_bl_lz_chk.res,E.eval,BinOp.eval,CmpOp.eval]
              simp only [h6_s8,signExtend_byte_bge_zero flB,decide_eq_false hlz];dc
             have st_dc:=vmBlk b_lz_dist_call (by dc) h7 h7_pc trivial
             set hdc:=b_lz_dist_call.res.toState h7
             have hdc_a0:hdc.getReg .x10=W64 (flB.toNat &&& 15):=by
              change h7.getReg .x24 &&& 15#64=_
              rw [show h7.getReg .x24=flB.signExtend 64 from h6_s8,signExtend_byte_and_15]
             have hdc_bs:BitStAt hdc st1 :=
              { posLe:=h7_inv.bs.posLe,bsEq:=h7_inv.bs.bsEq,bufLt:=h7_inv.bs.bufLt,remLe:=h7_inv.bs.remLe,
                s2:=h7_inv.bs.s2,s3:=h7_inv.bs.s3,s4:=h7_inv.bs.s4 }
             obtain ⟨hrbS,krb,hkrb,st_rb,hrb_pc,hrb_a0,hd0_lt,hrb_bs,hrb_boot,hrb_a3,hrb_mem⟩ :=
              step_read_bits (retpc:=PV 10) hdb_pos (by om) (h7_inv.blob.of_mem_eq (h':=hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a0 rfl (by dc)
             have st_ptr:=vmBlk b_lz_ptr_bias (by dc) hrbS hrb_pc trivial
             set hp:=b_lz_ptr_bias.res.toState hrbS
             have hp_t0:(hp.getReg .x8 - hp.getReg .x11)+0xfffffffffffffff8#64=VM_UOPS+W64 (8*(acc.length - (d0+1))):=by
              change hrbS.getReg .x8 - (hrbS.getReg .x11 <<< ((3#64:Word).toNat % 64))+0xfffffffffffffff8#64=_
              rw [hrb_boot.2.1.trans h7_inv.s0,hrb_a0]
              have hsh:((3#64:Word).toNat % 64)=3:=by dc
              have fold:∀ a b:Word,a - (b <<< 3)+0xfffffffffffffff8#64=a - ((b+1#64) <<< 3):=by
               intro a b
               rw [BitVec.shiftLeft_add_distrib,← sub_sub,sub_eq_add_neg _ ((1#64:Word) <<< 3),show -((1#64:Word) <<< 3)=0xfffffffffffffff8#64 by dc]
              rw [hsh,fold];apply BVE
              simp only [VM_UOPS,N_UOPS,BitVec.toNat_sub,BVA,BitVec.toNat_shiftLeft,
               BVO,Nat.shiftLeft_eq] at hacc_lt hd_le ⊢
              have:d0 < 2 ^ 16:=lt_of_lt_of_le hd0_lt (Nat.pow_le_pow_right (by dc) (by om))
              om
             have hp_t2:hp.getReg .x7=lzBias opB.toNat flB.toNat:=by
              change ((hrbS.getReg .x24 &&& 48#64) <<< ((31#64:Word).toNat % 64)) |||
               ((hrbS.getReg .x24 &&& 64#64) <<< ((hrbS.getReg .x25).toNat % 64))=_
              rw [hrb_boot.2.2.2.2.2.trans h6_s9,hrb_boot.2.2.2.2.1.trans h6_s8]
              unfold lzBias
              simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
             have hp_s9:hp.getReg .x25=W64 (lzLen opB.toNat tid):=by
              change hrbS.getReg .x25 &&& hrbS.getReg .x13=_
              rw [hrb_boot.2.2.2.2.2.trans h6_s9,hrb_a3.trans h5_t0]
              unfold lzLen;simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
             have hp_inv:BootInv hp h0 acc st2 :=
              { lenLe:=h7_inv.lenLe,sp:=hrb_boot.1.trans h7_inv.sp,
                s0:=hrb_boot.2.1.trans h7_inv.s0,s1:=hrb_boot.2.2.1.trans h7_inv.s1,
                bs:={ posLe:=hrb_bs.posLe,bsEq:=hrb_bs.bsEq,bufLt:=hrb_bs.bufLt,remLe:=hrb_bs.remLe,
                        s2:=hrb_bs.s2,s3:=hrb_bs.s3,s4:=hrb_bs.s4 },
                blob:=h7_inv.blob.of_mem_eq (h':=hp) hrb_mem,
                uops:=fun i hi => (hrb_mem _).trans (h7_inv.uops i hi),
                zeroTail:=fun i hge hilt => (hrb_mem _).trans (h7_inv.zeroTail i hge hilt),
                outM:=fun a ha => (hrb_mem a).trans (h7_inv.outM a ha) }
             obtain ⟨hcp,st_cp,hcp_pc,hcp_inv,_⟩ :=
              step_lz_cp (lzBias opB.toNat flB.toNat) (d0+1) (by om) (lzLen opB.toNat tid) hln_pos
               hd_le (by om) hlzc hp_inv rfl hp_t0 hp_t2 hp_s9
             have st_end:=vmBlk b_lz_end (by dc) hcp hcp_pc trivial
             set hback:=b_lz_end.res.toState hcp
             have st_link:=vmBlk b_link (by dc) hback rfl trivial
             set h8:=b_link.res.toState hback
             have h8_inv:BootInv h8 h0 acc' st2 :=
              { lenLe:=hcp_inv.lenLe,sp:=hcp_inv.sp,s0:=hcp_inv.s0,s1:=hcp_inv.s1,
                bs:={ posLe:=hcp_inv.bs.posLe,bsEq:=hcp_inv.bs.bsEq,bufLt:=hcp_inv.bs.bufLt,remLe:=hcp_inv.bs.remLe,
                        s2:=hcp_inv.bs.s2,s3:=hcp_inv.bs.s3,s4:=hcp_inv.bs.s4 },
                blob:=hcp_inv.blob,uops:=hcp_inv.uops,zeroTail:=hcp_inv.zeroTail,outM:=hcp_inv.outM }
             obtain ⟨hf',ktail,stf,hktail,st_tail,hf'_pc,hf'_link,hf'_inv,hout_len⟩ :=
              ih (rem+1 - (lzLen opB.toNat tid)) (by om) fuel (by om) hdec h8_inv rfl (fun _ => rfl)
             have st_lz_all:Steps emuKeygenImage h7 (2+krb+7+7*(lzLen opB.toNat tid)+2)
                 (2+krb+7+7*(lzLen opB.toNat tid)+2) h8 :=
              Steps.of_eq (((((st_dc.trans st_rb).trans st_ptr).trans st_cp).trans st_end).trans st_link)
               (by dsimp only [b_lz_dist_call.res,b_lz_ptr_bias.res,b_lz_end.res,b_link.res])
               (by dsimp only [b_lz_dist_call.res,b_lz_ptr_bias.res,b_lz_end.res,b_link.res])
             exact ⟨hf',(1+2+ktag+1+1)+(2+krb+7+7*(lzLen opB.toNat tid)+2)+ktail,stf,
              by om,(st_pre.trans st_lz_all).trans st_tail,hf'_pc,hf'_link,hf'_inv,hout_len⟩
       · have hlz_0:(flB.toNat &&& 128)=0:=by om
         have hlzb:((flB.toNat &&& 128) != 0)=false:=by simp [hlz_0]
         simp only [hlzb,Bool.false_eq_true,↓reduceIte] at hdec
         have h7_pc:h7.pc=PC_BOOT_LIT:=by
          simp only [h7,Result.toState_pc,b_bl_lz_chk.res,E.eval,BinOp.eval,CmpOp.eval]
          simp only [h6_s8,signExtend_byte_bge_zero flB,decide_eq_true hlz_0];dc
         have h7_s8:h7.getReg .x24=W64 flB.toNat :=
          (show h7.getReg .x24=flB.signExtend 64 from h6_s8).trans (signExtend_byte_eq_ofNat flB hlz_0)
         have h7_s9:h7.getReg .x25=opB.signExtend 64:=h6_s9
         have hsplit_lit:∃ rd8 rs1_8 rs2_8 imm st2 st3 st4 st5,
             (if flB.toNat &&& 32 != 0 then vmRegDecode vmTReg st1 else some (0,st1))=some (rd8,st2) /\
             (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8,st2)
              else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0,st2))=some (rs1_8,st3) /\
             (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3))=some (rs2_8,st4) /\
             (if flB.toNat &&& 28 == 0 then some (0#64,st4)
              else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7))=some (imm,st5) /\
             vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
              (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc)=some out:=by
          have htail3:∀ rd8 rs1_8 rs2_8 st4,
              (do
               let (immW,st8) ←
                if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7)
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc))=some out ->
              ∃ imm st5,
               (if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7))=some (imm,st5) /\
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc)=some out:=by
           intro rd8 rs1_8 rs2_8 st4 ht
           by_cases h16:(flB.toNat &&& 28 == 0)=true
           · simp only [h16,↓reduceIte,Bind.bind,Option.bind_some] at ht ⊢
             exact ⟨0#64,st4,rfl,ht⟩
           · simp only [h16,↓reduceIte] at ht ⊢
             cases him:vmImmediate vmTImm st4 with
             | none => simp [him] at ht
             | some p =>
              rcases p with ⟨w0,st7⟩
              simp only [him,Bind.bind,Option.bind_some] at ht ⊢
              exact ⟨w0 <<< immShiftAmt flB.toNat,st7,rfl,ht⟩
          have htail2:∀ rd8 rs1_8 st3,
              (do
               let (rs2_8,st4) ← if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3)
               let (immW,st8) ←
                if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7)
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc))=some out ->
              ∃ rs2_8 imm st4 st5,
               (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3))=some (rs2_8,st4) /\
               (if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7))=some (imm,st5) /\
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc)=some out:=by
           intro rd8 rs1_8 st3 ht
           by_cases h8:(flB.toNat &&& 64 != 0)=true
           · simp only [h8,↓reduceIte] at ht ⊢
             cases hr:vmRegDecode vmTReg st3 with
             | none => simp [hr] at ht
             | some p =>
              rcases p with ⟨rs2_8,st4⟩
              simp only [hr,Bind.bind,Option.bind_some] at ht
              obtain ⟨imm,st5,hi,hd⟩:=htail3 rd8 rs1_8 rs2_8 st4 ht
              exact ⟨rs2_8,imm,st4,st5,rfl,hi,hd⟩
           · simp only [h8,↓reduceIte,Bind.bind,Option.bind_some] at ht ⊢
             obtain ⟨imm,st5,hi,hd⟩:=htail3 rd8 rs1_8 0 st3 ht
             exact ⟨0,imm,st3,st5,rfl,hi,hd⟩
          have htail1:∀ rd8 st2,
              (do
               let (rs1_8,st3) ←
                if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8,st2)
                else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0,st2)
               let (rs2_8,st4) ← if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3)
               let (immW,st8) ←
                if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7)
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc))=some out ->
              ∃ rs1_8 rs2_8 imm st3 st4 st5,
               (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8,st2)
                else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0,st2))=some (rs1_8,st3) /\
               (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0,st3))=some (rs2_8,st4) /\
               (if flB.toNat &&& 28 == 0 then some (0#64,st4)
                else do let (w0,st7) ← vmImmediate vmTImm st4;some (w0 <<< immShiftAmt flB.toNat,st7))=some (imm,st5) /\
               vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc)=some out:=by
           intro rd8 st2 ht
           by_cases h14:(flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0)=true
           · simp only [h14,↓reduceIte,Bind.bind,Option.bind_some] at ht ⊢
             obtain ⟨rs2_8,imm,st4,st5,hr2,hi,hd⟩:=htail2 rd8 rd8 st2 ht
             exact ⟨rd8,rs2_8,imm,st2,st4,st5,rfl,hr2,hi,hd⟩
           · simp only [h14,↓reduceIte] at ht ⊢
             by_cases h2:(flB.toNat &&& 1 != 0)=true
             · simp only [h2,↓reduceIte] at ht ⊢
               cases hr:vmRegDecode vmTReg st2 with
               | none => simp [hr] at ht
               | some p =>
                rcases p with ⟨rs1_8,st3⟩
                simp only [hr,Bind.bind,Option.bind_some] at ht
                obtain ⟨rs2_8,imm,st4,st5,hr2,hi,hd⟩:=htail2 rd8 rs1_8 st3 ht
                exact ⟨rs1_8,rs2_8,imm,st3,st4,st5,rfl,hr2,hi,hd⟩
             · simp only [h2,↓reduceIte,Bind.bind,Option.bind_some] at ht ⊢
               obtain ⟨rs2_8,imm,st4,st5,hr2,hi,hd⟩:=htail2 rd8 0 st2 ht
               exact ⟨0,rs2_8,imm,st2,st4,st5,rfl,hr2,hi,hd⟩
          by_cases h1:(flB.toNat &&& 32 != 0)=true
          · rw [if_pos h1] at hdec
            cases hr:vmRegDecode vmTReg st1 with
            | none => simp [hr] at hdec
            | some p =>
             rcases p with ⟨rd8,st2⟩
             rw [hr] at hdec;simp only [Bind.bind,Option.bind_some] at hdec
             obtain ⟨rs1_8,rs2_8,imm,st3,st4,st5,hr1,hr2,hi,hd⟩:=htail1 rd8 st2 hdec
             exact ⟨rd8,rs1_8,rs2_8,imm,st2,st3,st4,st5,(by rw [if_pos h1]),hr1,hr2,hi,hd⟩
          · rw [if_neg h1] at hdec
            obtain ⟨rs1_8,rs2_8,imm,st3,st4,st5,hr1,hr2,hi,hd⟩:=htail1 0 st1 hdec
            exact ⟨0,rs1_8,rs2_8,imm,st1,st3,st4,st5,by rw [if_neg h1],hr1,hr2,hi,hd⟩
         obtain ⟨rd8,rs1_8,rs2_8,imm,st2,st3,st4,st5,hrd,hrs1,hrs2,himm,hdec4⟩:=hsplit_lit
         have hflags:flB.toNat &&& 32=0 -> flB.toNat &&& 2=0:=by
          have hget:vmTagInfo.getD (2*tid+1) 0#8=flB:=by
           simp [List.getD,hflB]
          have ha:=literal_flags ⟨tid,tidlt⟩
          simp only [hget,hlz_0,true_implies] at ha
          exact ha
         obtain ⟨hl8,klit,hklit,st_lit,hl8_pc,hl8_link,hl8_inv⟩ :=
          step_boot_lit hacc_lt h7_inv h7_pc h7_s8 h7_s9 hflags hrd hrs1 hrs2 himm
         obtain ⟨hf',ktail,stf,hktail,st_tail,hf'_pc,hf'_link,hf'_inv,hout_len⟩ :=
          ih rem (by om) fuel (by simp;om) hdec4 hl8_inv hl8_pc (fun _ => hl8_link)
         exact ⟨hf',(1+2+ktag+1+1)+klit+ktail,stf,by om,
          (st_pre.trans st_lit).trans st_tail,hf'_pc,hf'_link,hf'_inv,hout_len⟩
theorem step_zero_blob :
    ∀ n k (_hn:0 < n) (_hk:k+n=KG_BLOB_DWORDS) {h:MachineState},
     h.pc=PC_ZERO_BLOB ->
     h.getReg .x2=W64 (VM_DATA_BASE+8*k) ->
     h.getReg .x18=0xffffb8#64 ->
     ∃ h',Steps emuKeygenImage h (3*n) (3*n) h' /\
      h'.pc=PV 87 /\
      (∀ r:Reg,r ≠ .x2 -> h'.getReg r=h.getReg r) /\
      (∀ a:Word,h'.getMem a =
       if ∃ j < n,a=W64 (VM_DATA_BASE+8*(k+j)) then 0#64 else h.getMem a):=by
 intro n
 induction n with
 | zero => intro _ hn;om
 | succ n ih =>
  intro k _ hk h hpc hsp ht0
  have hv:accessValid (W64 (VM_DATA_BASE+8*k)) 8=true:=by
   apply accessValid_of_nat _ 8
   · simp only [BVO,VM_DATA_BASE,KG_BLOB_DWORDS,MEMORY_BYTES] at hk ⊢;om
   · simp only [BVO,VM_DATA_BASE,KG_BLOB_DWORDS] at hk ⊢;om
  have hobl:b_zero_blob.res.obligs h:=by
   simp only [Result.obligs,b_zero_blob.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    hsp,BVZ]
   exact hv
  have st1:=vmBlk b_zero_blob (by dc) h hpc hobl
  set h1:=b_zero_blob.res.toState h
  have h1_sp:h1.getReg .x2=W64 (VM_DATA_BASE+8*(k+1)):=by
   change h.getReg .x2+8#64=_
   rw [hsp];apply BVE
   simp only [BVA,BVO,VM_DATA_BASE,KG_BLOB_DWORDS] at hk ⊢;om
  have h1_mem:∀ a,h1.getMem a =
      if a=W64 (VM_DATA_BASE+8*k) then 0#64 else h.getMem a:=by
   intro a
   simp only [h1,Result.toState_getMem,b_zero_blob.res,memEval,Addr.eval,E.eval,
    hsp,BVZ]
  have h1_reg:∀ r:Reg,r ≠ .x2 -> h1.getReg r=h.getReg r:=fun r hr => by
   cases r <;> first | exact absurd rfl hr | rfl
  by_cases hn0:n=0
  · rw [hn0] at hk ⊢
    have hk_last:k=250:=by unfold KG_BLOB_DWORDS at hk;om
    have h1_pc:h1.pc=PV 87:=by
     simp only [h1,Result.toState_pc,b_zero_blob.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [show h.getReg .x2+8#64=W64 (VM_DATA_BASE+8*(k+1)) from h1_sp,
         hk_last,ht0];dc
    refine ⟨h1,Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
     h1_pc,h1_reg,fun a => ?_⟩
    rw [h1_mem]
    by_cases heq:a=W64 (VM_DATA_BASE+8*k)
    · rw [if_pos heq,if_pos ⟨0,by om,by simpa using heq⟩]
    · rw [if_neg heq,if_neg (by rintro ⟨j,hj,rfl⟩;exact heq (by congr 2;om))]
  · have hult:BitVec.ult (W64 (VM_DATA_BASE+8*(k+1))) 0xffffb8#64=true:=by
     simp only [BitVec.ult,BVO,VM_DATA_BASE,KG_BLOB_DWORDS,decide_eq_true_eq] at hk ⊢;om
    have h1_pc:h1.pc=PC_ZERO_BLOB:=by
     simp only [h1,Result.toState_pc,b_zero_blob.res,E.eval,BinOp.eval,CmpOp.eval]
     simp only [show h.getReg .x2+8#64=W64 (VM_DATA_BASE+8*(k+1)) from h1_sp,
         ht0,hult];dc
    obtain ⟨h2,st2,h2_pc,h2_reg,h2_mem⟩ :=
     ih (k+1) (by om) (by om) h1_pc h1_sp ((h1_reg .x18 (by dc)).trans ht0)
    refine ⟨h2,Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res];om) (by dsimp only [b_zero_blob.res];om),
     h2_pc,fun r hr => (h2_reg r hr).trans (h1_reg r hr),fun a => ?_⟩
    rw [h2_mem a,h1_mem a]
    by_cases hex:∃ j < n,a=W64 (VM_DATA_BASE+8*(k+1+j))
    · obtain ⟨j,hj,rfl⟩:=hex
      rw [if_pos ⟨j,hj,rfl⟩,if_pos ⟨j+1,by om,by congr 2;omega⟩]
    · rw [if_neg hex]
      by_cases heq:a=W64 (VM_DATA_BASE+8*k)
      · rw [if_pos heq,if_pos ⟨0,by om,by simpa using heq⟩]
      · rw [if_neg heq,if_neg]
        rintro ⟨j,hj,rfl⟩
        cases j with
        | zero => exact heq (by simp)
        | succ j' => exact hex ⟨j',by om,by congr 2;omega⟩
private theorem writeBytesAsWords_nil (s:MachineState) (base:Word) :
    s.writeBytesAsWords base []=s:=by
 unfold MachineState.writeBytesAsWords;rfl
private theorem writeBytesAsWords_append_mul8 :
    ∀ (n:Nat) (s:MachineState) (base:Word) (xs ys:List Byte),
     xs.length=8*n ->
     s.writeBytesAsWords base (xs ++ ys) =
      (s.writeBytesAsWords base xs).writeBytesAsWords (base+W64 (8*n)) ys:=by
 intro n
 induction n with
 | zero =>
  intro s base xs ys hx
  have:xs=[]:=List.eq_nil_of_length_eq_zero hx
  subst this;simp [writeBytesAsWords_nil]
 | succ n ih =>
  intro s base xs ys hx
  have hne:xs ≠ []:=by intro h;subst h;simp at hx
  rcases List.exists_cons_of_ne_nil hne with ⟨b,bs,rfl⟩
  have htake:((b :: bs) ++ ys).take 8=(b :: bs).take 8:=by
   rw [List.take_append_of_le_length (by om)]
  have hdrop:((b :: bs) ++ ys).drop 8=(b :: bs).drop 8 ++ ys:=by
   rw [List.drop_append_of_le_length (by om)]
  rw [List.cons_append,MachineState.writeBytesAsWords,MachineState.writeBytesAsWords]
  rw [← List.cons_append,htake,hdrop]
  have hlen:((b :: bs).drop 8).length=8*n:=by
   simp only [List.length_drop,List.length_cons] at hx ⊢;om
  rw [ih _ (base+8) _ _ hlen]
  congr 1
  have h8:(8:Word)+W64 (8*n)=W64 (8*(n+1)):=by
   rw [show (8:Word)=W64 8 from rfl,← BitVec.ofNat_add];congr 1;om
  rw [BitVec.add_assoc,h8]
private theorem writeBytesAsWords_mem_only :
    ∀ (n:Nat) (s:MachineState) (base:Word) (xs:List Byte) (a:Word),
     xs.length=8*n ->
     (∀ j < n,a ≠ base+W64 (8*j)) ->
     (s.writeBytesAsWords base xs).getMem a=s.getMem a:=by
 intro n
 induction n with
 | zero =>
  intro s base xs a hx _
  have:xs=[]:=List.eq_nil_of_length_eq_zero hx
  subst this;rw [writeBytesAsWords_nil]
 | succ n ih =>
  intro s base xs a hx hne
  have hne0:xs ≠ []:=by intro h;subst h;simp at hx
  rcases List.exists_cons_of_ne_nil hne0 with ⟨b,bs,rfl⟩
  rw [MachineState.writeBytesAsWords]
  rw [ih _ (base+8) _ a (by simp only [List.length_drop,List.length_cons] at hx ⊢;om) (fun j hj => by
   have:=hne (j+1) (by om)
   have heq:base+8+W64 (8*j)=base+W64 (8*(j+1)):=by
    have h8:(8:Word)+W64 (8*j)=W64 (8*(j+1)):=by
     rw [show (8:Word)=W64 8 from rfl,← BitVec.ofNat_add];congr 1;om
    rw [BitVec.add_assoc,h8]
   rw [heq];exact this)]
  exact setMem_getMem_ne s _ (by simpa using hne 0 (by om))
private theorem writeBytesAsWords_s54KgData_mem_only (s:MachineState) (a:Word)
    (hne:∀ j < 9,a ≠ 0xffffb8#64+W64 (8*j)) :
    (s.writeBytesAsWords 0xffffb8#64 s54KgData).getMem a=s.getMem a :=
 writeBytesAsWords_mem_only 9 s 0xffffb8#64 s54KgData a (by simp [s54Kg_dataLen]) hne
private theorem writeBytesAsWords_congr_mem (s1 s2:MachineState) (base:Word) (bs:List Byte) (a:Word)
    (heq:s1.getMem a=s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a=(s2.writeBytesAsWords base bs).getMem a:=by
 induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
 | h bs ih =>
  cases bs with
  | nil => rw [writeBytesAsWords_nil,writeBytesAsWords_nil];exact heq
  | cons b bs' =>
   rw [MachineState.writeBytesAsWords,MachineState.writeBytesAsWords]
   apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length;simp)
   by_cases hhit:a=base
   · subst hhit;simp [MachineState.setMem,MachineState.getMem]
   · rw [setMem_getMem_ne s1 _ hhit,setMem_getMem_ne s2 _ hhit,heq]
private theorem getMem_emuKgInit_vs_natKgInit (sk:SecretKey) (a:Word)
    (hnotblob:∀ j < KG_BLOB_DWORDS,a ≠ W64 (VM_DATA_BASE+8*j)) :
    (emuKgInit sk).getMem a=(natKgInit sk).getMem a:=by
 unfold emuKgInit natKgInit
 change ((initialMachine.writeBytesAsWords (W64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).getMem a =
  ((initialMachine.writeBytesAsWords 0xffffb8#64 s54KgImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).getMem a
 apply writeBytesAsWords_congr_mem
 rw [emuKeygen_dataBase]
 change (initialMachine.writeBytesAsWords (W64 VM_DATA_BASE) vmKgData).getMem a =
  (initialMachine.writeBytesAsWords 0xffffb8#64 s54KgData).getMem a
 have hsplit:vmKgData=vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD:=(List.take_append_drop KG_BLOB_PAD vmKgData).symm
 rw [hsplit,writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (W64 VM_DATA_BASE)
     (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len,KG_BLOB_PAD,KG_BLOB_DWORDS])]
 have hbase_eq:W64 VM_DATA_BASE+W64 (8*KG_BLOB_DWORDS)=0xffffb8#64:=by dc
 rw [hbase_eq,vmKgData_tail]
 apply writeBytesAsWords_congr_mem
 apply writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (W64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
  (by simp [vmKgData_len,KG_BLOB_PAD,KG_BLOB_DWORDS])
 intro j hj
 have heq:W64 VM_DATA_BASE+W64 (8*j)=W64 (VM_DATA_BASE+8*j):=by
  apply BVE;simp only [BVA,BVO,VM_DATA_BASE,KG_BLOB_DWORDS] at hj ⊢;om
 rw [heq];exact hnotblob j hj
private theorem getMem_natKgInit_blob_zero (sk:SecretKey) (j:Nat) (hj:j < KG_BLOB_DWORDS) :
    (natKgInit sk).getMem (W64 (VM_DATA_BASE+8*j))=0#64:=by
 unfold natKgInit
 change ((initialMachine.writeBytesAsWords 0xffffb8#64 s54KgImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).getMem (W64 (VM_DATA_BASE+8*j))=0#64
 rw [writeBytesAsWords_mem_only 4 _ (W64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  simp only [BVA,BVO,VM_DATA_BASE,KG_BLOB_DWORDS] at hj hto;om)]
 change (initialMachine.writeBytesAsWords 0xffffb8#64 s54KgData).getMem (W64 (VM_DATA_BASE+8*j))=0#64
 rw [writeBytesAsWords_s54KgData_mem_only initialMachine _ (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  simp only [BVA,BVO,VM_DATA_BASE,KG_BLOB_DWORDS] at hj hto;om)]
 rfl
private theorem getMem_emuKgInit_vm_zero (sk:SecretKey) (a:Word)
    (ha:VM_LO ≤ a.toNat /\ a.toNat < VM_HI) :
    (emuKgInit sk).getMem a=0#64:=by
 unfold emuKgInit
 change ((initialMachine.writeBytesAsWords (W64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).getMem a=0#64
 rw [emuKeygen_dataBase]
 rw [writeBytesAsWords_mem_only 4 _ (W64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  simp only [BVA,BVO,VM_LO,VM_HI] at ha hto;om)]
 change (initialMachine.writeBytesAsWords (W64 VM_DATA_BASE) vmKgData).getMem a=0#64
 have hsplit:vmKgData=vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD:=(List.take_append_drop KG_BLOB_PAD vmKgData).symm
 rw [hsplit,writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (W64 VM_DATA_BASE)
     (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len,KG_BLOB_PAD,KG_BLOB_DWORDS])]
 have hbase_eq:W64 VM_DATA_BASE+W64 (8*KG_BLOB_DWORDS)=0xffffb8#64:=by dc
 rw [hbase_eq,vmKgData_tail]
 rw [writeBytesAsWords_s54KgData_mem_only _ a (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  simp only [BVA,BVO,VM_LO,VM_HI] at ha hto;om)]
 rw [writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (W64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
     (by simp [vmKgData_len,KG_BLOB_PAD,KG_BLOB_DWORDS]) (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  simp only [BVA,BVO,VM_DATA_BASE,VM_LO,VM_HI,KG_BLOB_DWORDS] at hi ha hto;om)]
 rfl
private theorem blobAt_emuKgInit (sk:SecretKey):BlobAt (emuKgInit sk):=by
 intro k hk
 unfold emuKgInit
 change ((initialMachine.writeBytesAsWords (W64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).getByte (W64 (VM_DATA_BASE+k))=vmKgData[k]'hk
 rw [emuKeygen_dataBase]
 simp only [MachineState.getByte]
 rw [writeBytesAsWords_mem_only 4 _ (W64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
  intro heq;have hto:=congrArg BitVec.toNat heq
  rw [alignToDword_toNat] at hto
  simp only [BVA,BVO,VM_DATA_BASE] at hto
  rw [vmKgData_len] at hk;om)]
 have hb:=getByte_writeBytesAsWords_eq initialMachine (W64 VM_DATA_BASE) vmKgData
  (by dc) (by rw [vmKgData_len];dc) k hk
 have heq:W64 VM_DATA_BASE+W64 k=W64 (VM_DATA_BASE+k):=by
  apply BVE;simp only [BVA,BVO,VM_DATA_BASE]
  rw [vmKgData_len] at hk;om
 rw [heq] at hb
 exact hb
theorem boot_unpack (sk:SecretKey) :
    ∃ h' k,k ≤ 2500000 /\ Steps emuKeygenImage (emuKgInit sk) k k h' /\
     HostMatches s54KgUops64 h' (natKgInit sk):=by
 set h0:=emuKgInit sk
 have h0_pc:h0.pc=PV 0:=by
  simp only [h0,emuKgInit,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords];rfl
 have h0_sp:h0.getReg .x2=W64 VM_DATA_BASE:=by
  simp only [h0,emuKgInit,emuKeygen_dataBase]
  exact MachineState.getReg_setReg_eq (by dc)
 have h0_reg0:∀ r:Reg,r ≠ .x2 -> h0.getReg r=0#64:=by
  intro r hr
  have hwb:∀ (s:MachineState) (b:Word) (bs:List Byte),(s.writeBytesAsWords b bs).getReg r=s.getReg r:=by
   intro s b bs
   induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
   | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil]
    | cons b' bs' =>
     rw [MachineState.writeBytesAsWords]
     rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length;simp)]
     rfl
  simp only [h0,emuKgInit,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr),hwb]
  cases r <;> rfl
 have hobl0:b_boot_init.res.obligs h0:=by
  simp only [Result.obligs,b_boot_init.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h0_sp]
  dc
 have htab:h0.getMem (W64 VM_DATA_BASE+168#64)=0x27bbcbce00f825d0#64:=by
  change ((initialMachine.writeBytesAsWords (W64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
   (W64 0) (bytes sk)).getMem (W64 VM_DATA_BASE+168#64)=_
  rw [emuKeygen_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (W64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
   intro heq;have hto:=congrArg BitVec.toNat heq
   simp only [BVA,BVO,VM_DATA_BASE] at hto;om)]
  decide +kernel
 have st_init:=vmBlk b_boot_init (by dc) h0 h0_pc hobl0
 set h1:=b_boot_init.res.toState h0
 have h1_s2:h1.getReg .x18=W64 (VM_DATA_BASE+OFF_BS):=by
  change h0.getReg .x2+W64 OFF_BS=_
  rw [h0_sp];dc
 have h1_inv:BootInv h1 h0 [] ⟨OFF_BS,vmKgData.drop OFF_BS,0,0⟩ :=
  { lenLe:=by simp,sp:=h0_sp,
    s0:=by change (0xf80000#64:Word)=VM_UOPS+W64 (8*[].length);dc,
    s1:=by
     simp only [h1,Result.toState_getReg,b_boot_init.res,RegFile.get,E.eval,UnOp.eval,Addr.eval,BinOp.eval,h0_sp,htab]
     dc,
    bs:={ posLe:=by rw [vmKgData_len];dc,bsEq:=rfl,bufLt:=by dc,remLe:=by dc,
            s2:=h1_s2,s3:=h0_reg0 .x19 (by dc),s4:=h0_reg0 .x20 (by dc) },
    blob:=(blobAt_emuKgInit sk).of_mem_eq (h':=h1) (fun _ => rfl),
    uops:=fun i hi => by simp at hi,
    zeroTail:=fun i _ hilt => getMem_emuKgInit_vm_zero sk _ (by
     simp only [VM_UOPS,VM_LO,VM_HI,N_UOPS,BVA,BVO] at hilt ⊢;om),
    outM:=fun _ _ => rfl }
 obtain ⟨h2,klp,stf,hklp,st_lp,h2_pc,h2_link,h2_inv,_,hpos⟩ :=
  step_boot_loop N_UOPS N_UOPS (by simp) vmDecodeKg_eq h1_inv rfl (fun h => absurd h (by dc))
 have h2_regs:h2.getReg .x9=0xf825d0#64:=h2_inv.s1
 have hobl_done:b_boot_done.res.obligs h2:=by
  simp only [Result.obligs,b_boot_done.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h2_regs] <;> dc
 have st_done:=vmBlk b_boot_done (by dc) h2 h2_pc hobl_done
 set h3:=b_boot_done.res.toState h2
 have h3_t0:h3.getReg .x18=0xffffb8#64:=by
  simp only [h3,Result.toState_getReg,b_boot_done.res,RegFile.get,E.eval,BinOp.eval,h2_inv.bs.s2,hpos]
  dc
 have h3_sp:h3.getReg .x2=W64 (VM_DATA_BASE+8*0):=by
  change h2.getReg .x2=_;simpa using h2_inv.sp
 have h3_mem:∀ a,h3.getMem a=if a=0xf82668#64 then 0xffffb8#64 else h2.getMem a:=by
  intro a
  simp only [h3,Result.toState_getMem,b_boot_done.res,memEval,Addr.eval,E.eval,BinOp.eval,
   h2_regs,h2_inv.bs.s2,hpos]
  rfl
 obtain ⟨h4,st_zb,h4_pc,h4_reg,h4_mem⟩ :=
  step_zero_blob KG_BLOB_DWORDS 0 (by dc) (by dc) rfl h3_sp h3_t0
 have st_fin:=vmBlk b_boot_fin (by dc) h4 h4_pc trivial
 set h5:=b_boot_fin.res.toState h4
 have h5_mem:∀ a,h5.getMem a=h4.getMem a:=fun _ => rfl
 have hnat_pc:(natKgInit sk).pc=0x1000#64:=by
  simp only [natKgInit,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords];rfl
 have hnat_reg:∀ r:Reg,(natKgInit sk).getReg r=if r=.x2 then 0xffffb8#64 else 0#64:=by
  intro r
  have hwb:∀ (s:MachineState) (b:Word) (bs:List Byte),(s.writeBytesAsWords b bs).getReg r=s.getReg r:=by
   intro s b bs
   induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
   | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil]
    | cons b' bs' =>
     rw [MachineState.writeBytesAsWords]
     rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length;simp)]
     rfl
  unfold natKgInit
  by_cases hr2:r=.x2
  · subst hr2;rw [if_pos rfl];exact MachineState.getReg_setReg_eq (by dc)
  · rw [if_neg hr2,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2),hwb,hwb];cases r <;> rfl
 refine ⟨h5,3+klp+2+3*KG_BLOB_DWORDS+1,by simp only [N_UOPS,KG_BLOB_DWORDS] at hklp ⊢;om,
  Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
   (by dsimp only [b_boot_init.res,b_boot_done.res,b_boot_fin.res])
   (by dsimp only [b_boot_init.res,b_boot_done.res,b_boot_fin.res]),
  { pcH:=rfl,
    s0H:=(h4_reg .x8 (by dc)).trans rfl,
    s1H:=(h4_reg .x9 (by dc)).trans h2_regs,
    s2H:=hnat_pc.symm,
    s4H:=(h4_reg .x21 (by dc)).trans h2_link,
    uopsH:=fun idx hi => by
     rw [h5_mem,h4_mem]
     have hnotz:¬ ∃ j < KG_BLOB_DWORDS,VM_UOPS+W64 (8*idx)=W64 (VM_DATA_BASE+8*(0+j)):=by
      rintro ⟨j,hj,heq⟩;have hto:=congrArg BitVec.toNat heq
      have hlen:s54KgUops64.length=N_UOPS:=kgUops_len
      simp only [VM_UOPS,VM_DATA_BASE,N_UOPS,KG_BLOB_DWORDS,BVA,BVO] at hto hlen hj ⊢;om
     rw [if_neg hnotz,h3_mem]
     have hlt:idx < 1210:=by have:s54KgUops64.length=N_UOPS:=kgUops_len;unfold N_UOPS at this;om
     have hne_sp:VM_UOPS+W64 (8*idx) ≠ 0xf82668#64:=by
      intro heq;have hto:=congrArg BitVec.toNat heq;simp only [VM_UOPS,BVA,BVO] at hto;om
     rw [if_neg hne_sp]
     have hu:=h2_inv.uops idx (by simp [hi])
     simpa [List.reverse_reverse] using hu,
    regsH:=fun r => by
     rw [h5_mem,h4_mem,hnat_reg r]
     have hr:vmSlot r < 32:=by cases r <;> dc
     have hnotz:¬ ∃ j < KG_BLOB_DWORDS,VM_REGS+W64 (8*vmSlot r)=W64 (VM_DATA_BASE+8*(0+j)):=by
      rintro ⟨j,hj,heq⟩;have hto:=congrArg BitVec.toNat heq
      simp only [VM_REGS,VM_DATA_BASE,KG_BLOB_DWORDS,BVA,BVO] at hto hj;om
     rw [if_neg hnotz,h3_mem]
     by_cases hr2:r=.x2
     · subst hr2
       rw [if_pos (by decide:VM_REGS+W64 (8*vmSlot Reg.x2)=0xf82668#64),if_pos rfl]
     · have hne2:VM_REGS+W64 (8*vmSlot r) ≠ 0xf82668#64:=by
        intro heq;have hto:=congrArg BitVec.toNat heq
        simp only [VM_REGS,BVA,BVO] at hto
        have h2:vmSlot r=19:=by om
        cases r <;> first | exact hr2 rfl | (simp [vmSlot] at h2)
       rw [if_neg hne2,if_neg hr2]
       rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS,BVA,BVO];om))]
       exact getMem_emuKgInit_vm_zero sk _ (by simp only [VM_REGS,VM_LO,VM_HI,BVA,BVO];om),
    memH:=fun a ha => by
     rw [h5_mem,h4_mem]
     by_cases hz:∃ j < KG_BLOB_DWORDS,a=W64 (VM_DATA_BASE+8*(0+j))
     · rw [if_pos hz]
       obtain ⟨j,hj,rfl⟩:=hz
       simpa [Nat.zero_add] using (getMem_natKgInit_blob_zero sk j hj).symm
     · rw [if_neg hz,h3_mem]
       have hne_sp:a ≠ 0xf82668#64:=by
        unfold SafeWord VM_LO VM_HI at ha;rintro rfl;simp at ha
       rw [if_neg hne_sp]
       have hout:a.toNat < VM_LO \/ 0xf825d0 ≤ a.toNat:=by
        unfold SafeWord VM_LO VM_HI at ha;unfold VM_LO;om
       rw [h2_inv.outM a hout]
       exact getMem_emuKgInit_vs_natKgInit sk a (fun j hj heq => hz ⟨j,hj,by simpa using heq⟩) }⟩
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
end
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 8000
theorem emu_steps {g g':MachineState} {k c:Nat}
    (hst:SafeSteps allocatedImage g k c g') :
    ∀ {h:MachineState},HostMatches s54KgUops64 h g ->
     ∃ h' hk hc,hk ≤ 30*k /\ hc ≤ 30*k /\
      Steps emuKeygenImage h hk hc h' /\
      HostMatches s54KgUops64 h' g':=by
 induction hst with
 | refl s =>
  intro h hm
  exact ⟨h,0,0,by om,by om,Steps.refl h,hm⟩
 | @step s t u i k' c' hf hs hsafe _ _ ih =>
  intro h hm
  obtain ⟨h1,hk1,hc1,hle1,hce1,st1,hm1⟩:=emu_ordinary_step hm hf hs hsafe
  obtain ⟨h2,hk2,hc2,hle2,hce2,st2,hm2⟩:=ih hm1
  exact ⟨h2,hk1+hk2,hc1+hc2,by om,by om,st1.trans st2,hm2⟩
theorem SafeSimRun0.emulate {g:MachineState} {α:Type}
    {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hrun:SafeSimRun0 allocatedImage g ideal m P) :
    ∀ {h:MachineState},HostMatches s54KgUops64 h g ->
     ∀ (fuel:Nat),30*m ≤ fuel ->
      ∀ {β:Type} (cont:α -> OracleComp HashSpec β) (R:Execution -> β -> Nat -> Nat -> Prop),
       (∀ t a c h' hk hc,P t a c -> c.steps ≤ m ->
        hk ≤ 30*c.steps -> hc ≤ 30*c.steps ->
        HostMatches s54KgUops64 h' t ->
        ExecSim (fun e b tailBlks tailCalls =>
         R (e.charge (hc+ORACLE_QUERY_RISCV_CYCLES*c.blocks) c.blocks)
          b (c.blocks+tailBlks) (c.calls+tailCalls))
         (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) ->
       ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont):=by
 induction hrun with
 | @of_steps_val s t k cyc α val hst =>
  intro h hm fuel hfuel β cont R hcont
  obtain ⟨h',hk,hc,hle,hce,rst,hm'⟩:=emu_steps hst hm
  have hfk:fuel - hk+hk=fuel:=by om
  rw [← hfk,rst.execute (fuel - hk),pure_bind]
  apply ExecSim.map_left (fun r => r.charge hc 0)
  have hres:=hcont t val ⟨k,cyc,0,0⟩ h' hk hc ⟨rfl,rfl,rfl⟩ le_rfl hle hce hm'
  simpa [Nat.mul_zero,Nat.add_zero] using hres
 | @of_hash s q hf ht0 hv hsafe hq _ =>
  intro h hm fuel hfuel β cont R hcont
  obtain ⟨he,ke,hke,ste,hfe,hpe,hs0,hs1,hs2,hs4,ht3,h5,h10,h11,h12,hmem⟩ :=
   emu_ecall_pre hm hf
  obtain ⟨hv_he,hq_he⟩:=emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
  have hke_fuel:(fuel - ke)+ke=fuel:=by om
  rw [← hke_fuel,ste.execute (fuel - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel:(fuel - ke - 1)+1=fuel - ke:=by om
  rw [← h1_fuel,execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he,hq_he,hq]
  apply ExecSim.query_bind
  intro a
  apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks)
  obtain ⟨h',stpost,hm'⟩:=emu_hash_post a hm hpe hs0 hs1 hs2 hs4 ht3 h12 hmem hv hsafe
  have hpost_fuel:(fuel - ke - 1 - 3)+3=fuel - ke - 1:=by om
  rw [← hpost_fuel,stpost.execute (fuel - ke - 1 - 3)]
  apply ExecSim.map_left (fun r => r.charge 6 0)
  have hsub:fuel - ke - 1 - 3=fuel - (ke+4):=by om
  rw [hsub]
  have hres:=hcont (writeHash s a) a ⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩
   h' (ke+4) (ke+6) ⟨rfl,rfl⟩ le_rfl (by dsimp only;om) (by dsimp only;om) hm'
  refine hres.conseq ?_
  intro e b tailBlks tailCalls hr
  have hchg:((e.charge 6 0).charge (ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks).charge ke 0 =
      e.charge (ke+6+ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks:=by
   simp only [charge_charge,Nat.zero_add,Nat.add_zero]
   congr 1;om
  rw [hchg];exact hr
 | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
  intro h hm fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply ih₁ hm fuel (by om) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
  have hbd:=hbound t a c₁ hp₁ hst₁
  apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by om) cont
   (fun e b tailBlks tailCalls =>
    R (e.charge (hc₁+ORACLE_QUERY_RISCV_CYCLES*c₁.blocks) c₁.blocks)
     b (c₁.blocks+tailBlks) (c₁.calls+tailCalls))
  intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
  have hsub:fuel - hk₁ - hk₂=fuel - (hk₁+hk₂):=by om
  rw [hsub]
  have hres:=hcont u b (c₁.add c₂) h2 (hk₁+hk₂) (hc₁+hc₂)
   ⟨t,a,c₁,c₂,hp₁,hst₁,hp₂,hst₂,rfl⟩
   (by simp [ExecCost.add];om)
   (by simp [ExecCost.add];om)
   (by simp [ExecCost.add];om) hm₂
  refine hres.conseq ?_
  intro e g tailBlks tailCalls hr
  have hchg:(e.charge (hc₂+ORACLE_QUERY_RISCV_CYCLES*c₂.blocks) c₂.blocks).charge
        (hc₁+ORACLE_QUERY_RISCV_CYCLES*c₁.blocks) c₁.blocks =
      e.charge (hc₁+hc₂+ORACLE_QUERY_RISCV_CYCLES*(c₁.add c₂).blocks) (c₁.add c₂).blocks:=by
   simp only [charge_charge,ExecCost.add]
   congr 1;ring
  rw [hchg]
  simpa [ExecCost.add,Nat.add_assoc] using hr
 | @ghost s α γ g0 y m P _ ih =>
  intro h hm fuel hfuel β cont R hcont
  classical
  have ex : ∀ a,Out (Prod.fst <$> y) a → ∃ g,Out y (a,g) := fun a ha => ha (fun a => ∃ g,Out y (a,g)) <| by
   rw [map_eq_bind_pure_comp];exact (Out.all y).bind fun x hx => (show ∃ g,Out y (x.1,g) from ⟨x.2,hx⟩)
  obtain ⟨f,hf1,hf2⟩ : ∃ f : α → γ → γ,(∀ a g,Out (Prod.fst <$> y) a → Out y (a,f a g)) ∧ ∀ a g,Out y (a,g) → f a g = g :=
   ⟨fun a g => if Out y (a,g) then g else if h:∃ g,Out y (a,g) then h.choose else g,fun a g ha => by
    dsimp only;split_ifs with h1 h2
    · exact h1
    · exact h2.choose_spec
    · exact absurd (ex a ha) h2,fun a g h => if_pos h⟩
  rw [← PathInv.congr (f:=fun b => cont (b.1,f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
  exact execSim_ghost_base g0 (fun b => cont (b.1,f b.1 b.2)) y R _ fun g =>
   ih hm fuel hfuel (fun a => cont (a,f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
    hcont t (a,f a g) c h' hk hc ⟨hp.1,hf1 a g hp.2⟩ hst hle hce hm'
 | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
  intro h hm fuel hfuel β cont R hcont
  apply ih hm fuel (by om) cont R
  intro t a c h' hk hc hp hst hle hce hm''
  exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''
private theorem readBuffer_of_mem_eq {s1 s2:MachineState} (hm:∀ a,s1.getMem a=s2.getMem a)
    (addr n:Nat):readBuffer s1 addr n=readBuffer s2 addr n:=by
 unfold readBuffer;congr 1;apply Finset.sum_congr rfl
 intro i _;simp only [MachineState.getByte,hm]
def emuKgCycles (KS KB:Nat):Nat:=2500000+30*KS+ORACLE_QUERY_RISCV_CYCLES*KB+100
def GuestKgRun (KS KB:Nat):Prop :=
 ∀ sk:SecretKey,SafeSimRun s54KgImage (natKgInit sk) (keygenIdealS searchP sk) KS (fun t pk c =>
  fetch s54KgImage t=some (.base .ECALL) /\ t.getReg .x5=1#64 /\ t.getReg .x10=0#64 /\
  readBuffer t 32 16=pk /\ c.blocks ≤ KB)
theorem initialState_emuKg (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage)
    (sk:SecretKey):initialState (sub69 layout69 imgs) .keygen sk=emuKgInit sk:=by
 simp only [initialState,emuKgInit,sub69,code,inputBuffers,layout69,List.foldl]
theorem emu_keygen_sim_of_guest {KS KB:Nat} (hlim:emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun:GuestKgRun KS KB)
    (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage) (sk:SecretKey) :
    ExecSim
     (fun e pk blks _ => e.exit=.success /\ readBuffer e.state 32 16=pk /\
      e.compressions=blks /\ e.cycles ≤ emuKgCycles KS KB)
     (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
     (keygenIdealS searchP sk):=by
 rw [initialState_emuKg imgs code sk,code]
 obtain ⟨h0,kboot,hkboot,stboot,hm0⟩:=boot_unpack sk
 unfold emuKgCycles at hlim
 have hboot_fuel:(CYCLE_LIMIT - kboot)+kboot=CYCLE_LIMIT:=by om
 rw [← hboot_fuel,stboot.execute (CYCLE_LIMIT - kboot)]
 apply ExecSim.map_left (fun r => r.charge kboot 0)
 have hbind:keygenIdealS searchP sk >>= pure=keygenIdealS searchP sk:=bind_pure _
 rw [← hbind]
 apply SafeSimRun0.emulate (Cert.transfer (hrun sk)) hm0 (CYCLE_LIMIT - kboot) (by om) pure
 intro t pk c h' hk hc ⟨v,rv,⟨a,b,d,z,hbl⟩,_⟩ hst hle hce hm'
 obtain ⟨hfe,h5,h10,hpk⟩:=Cert.finish rv a b d z
 obtain ⟨he,ke,hke,ste,hfe_he,_,_,_,_,_,_,h5_he,h10_he,_,_,hmem_he⟩ :=
  emu_ecall_pre hm' hfe
 have hke_fuel:(CYCLE_LIMIT - kboot - hk - ke)+ke=CYCLE_LIMIT - kboot - hk:=by om
 rw [← hke_fuel,ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
 apply ExecSim.map_left (fun r => r.charge ke 0)
 have h1_fuel:(CYCLE_LIMIT - kboot - hk - ke - 1)+1=CYCLE_LIMIT - kboot - hk - ke:=by om
 rw [← h1_fuel,execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
 apply ExecSim.pure
 have hrb_he:readBuffer he 32 16=readBuffer h' 32 16:=readBuffer_of_mem_eq hmem_he 32 16
 have hrb_t:readBuffer h' 32 16=readBuffer t 32 16 :=
  hm'.readBuffer_eq (Or.inl (by dc))
 refine ⟨?_,?_,?_,?_⟩
 · simp [Execution.charge,h10_he,h10]
 · simp only [Execution.charge];rw [hrb_he,hrb_t,hpk]
 · simp [Execution.charge]
 · simp only [Execution.charge,emuKgCycles]
   have hb:=Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hbl
   have hs:=Nat.mul_le_mul_left 30 hst
   om
theorem emu_keygen_ok_of_guest {KS KB:Nat} (hlim:emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun:GuestKgRun KS KB) (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage) :
    ProgOkP layout69 imgs .keygen:=by
 intro h sk
 let sub:=sub69 layout69 imgs
 have sim:=emu_keygen_sim_of_guest hlim hrun imgs code sk
 have ho:=eval_run_output sub .keygen sk h
 have hb:=eval_run_compressions sub .keygen sk h
 have hy:=eval_run_cycles sub .keygen sk h
 have ha:=hashCalls_run sub .keygen sk h
 obtain ⟨h1,h2,h3,h4⟩:=sim.eval h
 refine ⟨?_,(hb.trans h3).trans (compBlocks_map h _ _).symm,
  (ha.trans (sim.hashCalls_eq h)).trans (hashCalls_map h _ _).symm,hy ▸ lt_of_le_of_lt h4 hlim⟩
 refine ho.trans ((if_pos h1).trans ?_)
 change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
 rw [evalWithAnswerFn_map]
 exact congrArg some h2
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
