import ShrincsGolfCandidate.Match.Machine.KgSort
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
set_option debug.skipKernelTC true
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine (merkleNodeOf_parts inMerkle_merkleNodeOf merkle_hiBit_zero RootInput
 MS_SA MS_SB MS_HN)
open ShrincsGolfCandidate.S2769.Machine.Sr (Tab TabOK AtN AtS Val lw fld EntAt EntsAt hd1 Chain Bkt Bkts
 NodeL WaitAt inB Twin ad Arr keyAt Dup)
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
theorem s54_call_safe {p tgt:Word} {w:BitVec 32} {off:BitVec 21}
    (hc:CodeAt s54KgImage p [w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:p+signExtend21 off=tgt) (s:MachineState) (hpc:s.pc=p) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=tgt /\ t.getReg .x1=p+4#64 /\
     t.getReg .x1 &&& ~~~1#64=p+4#64 /\ RegsPreserved [.x1] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 have hf:fetch s54KgImage s=some (.base (.JAL .x1 off)):=by
  rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BVZ p).symm),hd]
 refine ⟨_,SafeSteps.of_jal_ra hf,by change s.pc+signExtend21 off=tgt;rw [hpc];exact ht,
  by rw [jal_getReg_x1,hpc],by rw [jal_getReg_x1,hpc];exact bv_ret_align hc 1,
  fun r hr => jal_getReg_ne s _ _ (by simpa using hr),jal_getMem s _ _⟩
theorem s54_call_t2_safe {p tgt:Word} {w:BitVec 32} {off:BitVec 21}
    (hc:CodeAt s54KgImage p [w]) (hd:decodeInstruction w=some (.base (.JAL .x7 off)))
    (ht:p+signExtend21 off=tgt) (s:MachineState) (hpc:s.pc=p) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=tgt /\ t.getReg .x7=p+4#64 /\
     t.getReg .x7 &&& ~~~1#64=p+4#64 /\ RegsPreserved [.x7] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 have hf:fetch s54KgImage s=some (.base (.JAL .x7 off)):=by
  rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BVZ p).symm),hd]
 have hs:ordinaryStep s (.base (.JAL .x7 off)) =
     some ((s.setReg .x7 (s.pc+4#64)).setPC (s.pc+signExtend21 off)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]
 refine ⟨_,SafeSteps.step hf hs trivial trivial (SafeSteps.refl _),
  by change s.pc+signExtend21 off=tgt;rw [hpc];exact ht,
  by rw [MGR,MachineState.getReg_setReg_eq (by dc),hpc],
  by rw [MGR,MachineState.getReg_setReg_eq (by dc),hpc];exact bv_ret_align hc 1,
  fun r hr => by
   rw [MGR,MachineState.getReg_setReg_ne _ _ _ _ (by intro h;exact hr (by simp [h]))],
  fun a => by rw [MGM,MachineState.getMem_setReg]⟩
theorem s54_jmp_safe {p tgt:Word} {w:BitVec 32} {off:BitVec 21}
    (hc:CodeAt s54KgImage p [w]) (hd:decodeInstruction w=some (.base (.JAL .x0 off)))
    (ht:p+signExtend21 off=tgt) (s:MachineState) (hpc:s.pc=p) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=tgt /\
     (∀ r,t.getReg r=s.getReg r) /\ (∀ a,t.getMem a=s.getMem a):=by
 have hf:fetch s54KgImage s=some (.base (.JAL .x0 off)):=by
  rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BVZ p).symm),hd]
 have hs:ordinaryStep s (.base (.JAL .x0 off)) =
     some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+signExtend21 off)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]
 refine ⟨_,SafeSteps.step hf hs trivial trivial (SafeSteps.refl _),
  by change s.pc+signExtend21 off=tgt;rw [hpc];exact ht,
  fun r => by rw [MGR];simp [MachineState.setReg],
  fun a => by rw [MGM,MachineState.getMem_setReg]⟩
theorem s54_ret_reg_safe {base:Word} {code:List (BitVec 32)} {rs:Reg} {w:BitVec 32}
    (hc:CodeAt s54KgImage base code) (i:Nat) (hw:code[i]?=some w)
    (hd:decodeInstruction w=some (.base (.JALR .x0 rs 0#12)))
    (s:MachineState) (hpc:s.pc=base+W64 (4*i)) :
    SafeSteps s54KgImage s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)):=by
 have hf:fetch s54KgImage s=some (.base (.JALR .x0 rs 0#12)):=by
  rw [CodeAt.fetch_at hc i w hw s hpc,hd]
 have hs:ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
     some (s.setPC (s.getReg rs &&& ~~~1#64)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,
   show signExtend12 0#12=0#64 from rfl]
 exact SafeSteps.step hf hs trivial trivial (SafeSteps.refl _)
theorem s54_ret_t2_safe {base:Word} {code:List (BitVec 32)}
    (hc:CodeAt s54KgImage base code) (i:Nat) (hw:code[i]?=some 0x38067#32)
    (s:MachineState) (hpc:s.pc=base+W64 (4*i)) :
    SafeSteps s54KgImage s 1 1 (s.setPC (s.getReg .x7 &&& ~~~1#64)) :=
 s54_ret_reg_safe hc i hw rfl s hpc
theorem SafeSteps.of_lwu {image:Image} {s:MachineState} {rd rs1:Reg} {off:BitVec 12}
    (hf:fetch image s=some (.base (.LWU rd rs1 off)))
    (hv:safeAccessValid (s.getReg rs1+signExtend12 off) 4=true) :
    SafeSteps image s 1 1
     ((s.setReg rd ((s.getWord32 (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
 have hs:ordinaryStep s (.base (.LWU rd rs1 off)) =
     some ((s.setReg rd ((s.getWord32 (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,safeAccessValid_accessValid hv,execInstrBr]
 exact SafeSteps.step hf hs (by simpa [SafeInstr,memAccess] using safeAccessValid_safeWord hv) trivial (SafeSteps.refl _)
theorem SafeSteps.of_sw {image:Image} {s:MachineState} {rs1 rs2:Reg} {off:BitVec 12}
    (hf:fetch image s=some (.base (.SW rs1 rs2 off)))
    (hv:safeAccessValid (s.getReg rs1+signExtend12 off) 4=true) (hg:Guard s (.base (.SW rs1 rs2 off)):=by exact True.intro) :
    SafeSteps image s 1 1
     ((s.setWord32 (s.getReg rs1+signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc+4#64)):=by
 have hs:ordinaryStep s (.base (.SW rs1 rs2 off)) =
     some ((s.setWord32 (s.getReg rs1+signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc+4#64)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,safeAccessValid_accessValid hv,execInstrBr]
 exact SafeSteps.step hf hs (by simpa [SafeInstr,memAccess] using safeAccessValid_safeWord hv) hg (SafeSteps.refl _)
theorem ok_lo {a:Nat} (h8:a % 8=0) (hhi:a+8 ≤ VM_LO) :
    safeAccessValid (W64 a) 8=true:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 exact safeAccessValid_of_align8 h8 (by om) (Or.inl (by om))
theorem ok_hi {a:Nat} (h8:a % 8=0) (hlo:VM_HI ≤ a) (hhi:a+8 ≤ MEMORY_BYTES) :
    safeAccessValid (W64 a) 8=true :=
 safeAccessValid_of_align8 h8 hhi (Or.inr hlo)
theorem ok_sub_lo {a w:Nat} (hw:a % w=0) (hhi:a+w ≤ VM_LO) (hwpos:0 < w:=by decide) :
    safeAccessValid (W64 a) w=true:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 apply safeAccessValid_of_nat
 · rw [BVN (by om)];om
 · rw [BVN (by om)];exact hw
 · left;rw [BVN (by om)];om
theorem extractHalfword_zeroExtend_toNat (w:Word) (pos:Nat) :
    ((extractHalfword w pos).zeroExtend 64).toNat=w.toNat / 2 ^ (pos*16) % 2 ^ 16:=by
 simp only [extractHalfword,BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth,
  BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have h1:w.toNat / 2 ^ (pos*16) % 2 ^ 16 < 2 ^ 16:=Nat.mod_lt _ (by dc)
 exact NML (by om)
theorem extractWord32_zeroExtend_toNat (w:Word) (pos:Nat) :
    ((extractWord32 w pos).zeroExtend 64).toNat=w.toNat / 2 ^ (pos*32) % 2 ^ 32:=by
 simp only [extractWord32,BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth,
  BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have h1:w.toNat / 2 ^ (pos*32) % 2 ^ 32 < 2 ^ 32:=Nat.mod_lt _ (by dc)
 exact NML (by om)
theorem replaceWord32_0_toNat (w:Word) (v:BitVec 32) :
    (replaceWord32 w 0 v).toNat=v.toNat+(w.toNat / 2 ^ 32)*2 ^ 32:=by
 have hlt_v:v.toNat < 2 ^ 32:=v.isLt
 have hlt_w:w.toNat < 2 ^ 64:=w.isLt
 have hmask:∀ k < 64,(0xFFFFFFFF#64:Word).getLsbD k=decide (k < 32):=by
  intro k hk
  rw [BitVec.getLsbD_ofNat,decide_eq_true hk,Bool.true_and,
   show (4294967295:Nat)=2 ^ 32 - 1 from rfl,Nat.testBit_two_pow_sub_one]
 have heq:replaceWord32 w 0 v=W64 (v.toNat+(w.toNat / 2 ^ 32)*2 ^ 32):=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have hsum:v.toNat+w.toNat / 2 ^ 32*2 ^ 32 < 2 ^ 64:=by om
  simp only [replaceWord32,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
   BitVec.getLsbD_shiftLeft,Nat.zero_mul,Nat.sub_zero,Nat.not_lt_zero,not_false_eq_true,
   decide_true,Bool.true_and,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hi,
   hmask i hi,BitVec.getLsbD_ofNat,NML hsum]
  by_cases h32:i < 32
  · have hb:(v.toNat+w.toNat / 2 ^ 32*2 ^ 32).testBit i=v.toNat.testBit i:=by
     rw [← nat_lor_eq_add_of_shift hlt_v,Nat.testBit_or,
      Nat.testBit_shiftLeft,decide_eq_false (by om),Bool.false_and,Bool.or_false]
    rw [hb,BitVec.testBit_toNat]
    simp [h32]
  · have hv0:v.getLsbD i=false:=by
     rw [← BitVec.testBit_toNat]
     exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_v (Nat.pow_le_pow_right (by dc) (by om)))
    have hb:(v.toNat+w.toNat / 2 ^ 32*2 ^ 32).testBit i=w.toNat.testBit i:=by
     rw [← nat_lor_eq_add_of_shift hlt_v,Nat.testBit_or,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_v (Nat.pow_le_pow_right (by dc) (by om))),
      Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by om),Bool.true_and,
      Nat.testBit_div_two_pow,Nat.sub_add_cancel (by om)]
    rw [hb,BitVec.testBit_toNat]
    simp [h32,hv0]
 rw [heq,BVN (by om)]
theorem replaceWord32_1_toNat (w:Word) (v:BitVec 32) :
    (replaceWord32 w 1 v).toNat=w.toNat % 2 ^ 32+v.toNat*2 ^ 32:=by
 have hlt_v:v.toNat < 2 ^ 32:=v.isLt
 have hlt_w:w.toNat < 2 ^ 64:=w.isLt
 have hlt_m:w.toNat % 2 ^ 32 < 2 ^ 32:=Nat.mod_lt _ (by dc)
 have hmask:∀ k < 64,(0xFFFFFFFF#64:Word).getLsbD k=decide (k < 32):=by
  intro k hk
  rw [BitVec.getLsbD_ofNat,decide_eq_true hk,Bool.true_and,
   show (4294967295:Nat)=2 ^ 32 - 1 from rfl,Nat.testBit_two_pow_sub_one]
 have heq:replaceWord32 w 1 v=W64 (w.toNat % 2 ^ 32+v.toNat*2 ^ 32):=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have hsum:w.toNat % 2 ^ 32+v.toNat*2 ^ 32 < 2 ^ 64:=by om
  by_cases h32:i < 32
  · simp only [replaceWord32,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
     BitVec.getLsbD_shiftLeft,Nat.one_mul,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hi,
     BitVec.getLsbD_ofNat,NML hsum]
    have hb:(w.toNat % 2 ^ 32+v.toNat*2 ^ 32).testBit i=w.toNat.testBit i:=by
     rw [← nat_lor_eq_add_of_shift hlt_m,Nat.testBit_or,
      Nat.testBit_shiftLeft,decide_eq_false (by om),Bool.false_and,Bool.or_false,
      Nat.testBit_mod_two_pow,decide_eq_true h32,Bool.true_and]
    rw [hb,BitVec.testBit_toNat]
    simp [show ¬ 32 ≤ i by om,h32]
  · simp only [replaceWord32,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
     BitVec.getLsbD_shiftLeft,Nat.one_mul,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hi,
     hmask (i - 32) (by om),BitVec.getLsbD_ofNat,NML hsum]
    have hb:(w.toNat % 2 ^ 32+v.toNat*2 ^ 32).testBit i=v.toNat.testBit (i - 32):=by
     rw [← nat_lor_eq_add_of_shift hlt_m,Nat.testBit_or,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by dc) (by om))),
      Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by om),Bool.true_and]
    rw [hb,BitVec.testBit_toNat]
    simp [h32,show 32 ≤ i by om,show i - 32 < 64 by om,show i - 32 < 32 by om]
 rw [heq,BVN (by om)]
theorem replaceWord32_0_ofNat {a b v:Nat} (ha:a < 2 ^ 32) (hb:b < 2 ^ 32) (hv:v < 2 ^ 32) :
    replaceWord32 (W64 (a+b*2 ^ 32)) 0 ((W64 v).truncate 32) =
     W64 (v+b*2 ^ 32):=by
 apply BVE
 rw [replaceWord32_0_toNat,BVN (by om),BVN (by om),
  BitVec.truncate,BitVec.toNat_setWidth,BVN (by om),NML hv]
 om
theorem replaceWord32_1_ofNat {a b v:Nat} (ha:a < 2 ^ 32) (hb:b < 2 ^ 32) (hv:v < 2 ^ 32) :
    replaceWord32 (W64 (a+b*2 ^ 32)) 1 ((W64 v).truncate 32) =
     W64 (a+v*2 ^ 32):=by
 apply BVE
 rw [replaceWord32_1_toNat,BVN (by om),BVN (by om),
  BitVec.truncate,BitVec.toNat_setWidth,BVN (by om),NML hv]
 om
theorem extractWord32_0_ofNat {a b:Nat} (ha:a < 2 ^ 32) (hb:b < 2 ^ 32) :
    (extractWord32 (W64 (a+b*2 ^ 32)) 0).zeroExtend 64=W64 a:=by
 apply BVE
 rw [extractWord32_zeroExtend_toNat,BVN (by om),BVN (by om)]
 om
theorem extractWord32_1_ofNat {a b:Nat} (ha:a < 2 ^ 32) (hb:b < 2 ^ 32) :
    (extractWord32 (W64 (a+b*2 ^ 32)) 1).zeroExtend 64=W64 b:=by
 apply BVE
 rw [extractWord32_zeroExtend_toNat,BVN (by om),BVN (by om)]
 om
theorem bv_shl_ofNat_64 {a k:Nat} (hk:k < 64) (h:a*2 ^ k < 2 ^ 64) :
    (W64 a <<< k:Word)=W64 (a*2 ^ k):=by
 apply BVE
 rw [BitVec.toNat_shiftLeft,BVN (by
  have:1 ≤ 2 ^ k:=Nat.one_le_two_pow;nlinarith),BVN h,
  Nat.shiftLeft_eq,NML h]
theorem packHdr0_wotsLeaf_or_nonce (lf n hiMask:Nat) (hlf:lf < 4096) (hn:n < 128) (hhi:hiMask < 2 ^ 24) :
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 hiMask ||| (W64 n <<< 33) =
     packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 n hiMask:=by
 change packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 hiMask ||| (W64 n <<< 33) =
  packHdr0 0 KIND_WOTS_LEAF 3 lf 0 n hiMask
 rw [← packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 0 hiMask hhi,
  BitVec.or_assoc,BitVec.or_comm (W64 hiMask <<< 40),← BitVec.or_assoc,
  packHdr0_or_step KIND_WOTS_LEAF 3 lf 0 n hn,
  packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 n hiMask hhi]
def TipStaged128 (s:MachineState) (nds:List (List Node)):Prop :=
 ∀ lf < 412,
  let xs:=nds.getD lf []
  xs.length=3 /\
  s.getMem (W64 (0x70000+128*lf+8))=0#64 /\
  (∀ j < 3,
   s.getMem (W64 (0x70000+128*lf+16+16*j))=nodeLo0 (xs.getD j 0) /\
   s.getMem (W64 (0x70000+128*lf+24+16*j))=nodeLo1 (xs.getD j 0)) /\
  s.getMem (W64 (0x70000+128*lf+64)) =
   packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf xs)
theorem TipStaged128.frame {s t:MachineState} {nds:List (List Node)}
    (h:TipStaged128 s nds)
    (keep:∀ a:Nat,0x70000 ≤ a -> a < 0x7ce00 -> a % 128 ≠ 0 ->
     t.getMem (W64 a)=s.getMem (W64 a)) :
    TipStaged128 t nds:=by
 intro lf hlf
 obtain ⟨hlen,h8,hnds,h64⟩:=h lf hlf
 refine ⟨hlen,(keep _ (by om) (by om) (by om)).trans h8,fun j hj => ?_,
  (keep _ (by om) (by om) (by om)).trans h64⟩
 obtain ⟨h0,h1⟩:=hnds j hj
 exact ⟨(keep _ (by om) (by om) (by om)).trans h0,
  (keep _ (by om) (by om) (by om)).trans h1⟩
shrincs_block s54HnmSym:=rawRun {} (CODE_hout_nodem.take 10) S54_PC_hout_nodem 16
theorem s54_hout_nodem_safe (s:MachineState) (hpc:s.pc=S54_PC_hout_nodem)
    (ans:BitVec 256) (ha2:s.getReg .x12=ADDR_HOUT)
    (hm0:s.getMem ADDR_HOUT=ans.extractLsb' 0 64)
    (hm8:s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (hm16:s.getMem (ADDR_HOUT+16#64)=ans.extractLsb' 128 64) :
    ∃ t:MachineState,
     SafeSteps s54KgImage s 11 14 t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
     t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
     t.getReg .x12=0#64 /\
     RegsPreserved [.x6,.x7,.x10,.x11,.x12] s t /\
     (∀ a,t.getMem a=s.getMem a):=by
 have hst:=symRun_safe_sound s54HnmSym
  (by have h:=CodeAt.sub codeAt_hout_nodem 0 10 (by decide +kernel)
      rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54HnmSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,ha2]
   dc)
 set u:=s54HnmSym.res.toState s with hu
 have hupc:u.pc=S54_PC_hout_nodem+W64 (4*10):=rfl
 have hret:=SafeSteps.of_ret codeAt_hout_nodem 10 rfl u hupc
 have hregs:RegsPreserved [.x6,.x7,.x10,.x11,.x12] s u:=SymState.regsPreserved rfl s _
 obtain ⟨hp0,hp1,_⟩:=merkleNodeOf_parts ans
 refine ⟨_,(hst.trans hret).of_eq rfl rfl,?_,?_,?_,?_,?_,?_⟩
 · change u.getReg .x1 &&& ~~~1#64=_;rw [hregs .x1 (by dc)]
 · simp only [MGR,hu,Result.toState,SGR,
    s54HnmSym.res,RegFile.get,E.eval,ha2,hm0,hp0]
 · simp only [MGR,hu,Result.toState,SGR,
    s54HnmSym.res,RegFile.get,E.eval,BinOp.eval,ha2]
   change (((s.getMem (ADDR_HOUT+8#64) <<< 8) >>> 8) |||
    ((rv64_remu (s.getMem (ADDR_HOUT+16#64)) 135#64) <<< 56))=_
   rw [hm8,hm16];exact hp1.symm
 · rfl
 · intro r hr;rw [MGR];exact hregs r hr
 · intro a;rw [MGM];exact SymState.memEq_of_nil rfl s _ a
section
set_option maxHeartbeats 1800000
theorem tHmmSym (s:MachineState) (n:Nat) (h:s.getReg .x3=0x1000#64):Trace s { noAlias:=true } (CODE_hash_merge_m.take 9) S54_PC_hash_merge_m 12 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals first | (change (s.getReg .x3+0#64).toNat < 0x1060;rw [h];decide) | (change (s.getReg .x3+16#64).toNat < 0x1060;rw [h];decide) | (change (s.getReg .x3+24#64).toNat < 0x1060;rw [h];decide) | (change (s.getReg .x3+32#64).toNat < 0x1060;rw [h];decide) | (change (s.getReg .x3+40#64).toNat < 0x1060;rw [h];decide)
theorem tHjPre (s:MachineState) (n:Nat) (h:0x1060 ≤ (s.getReg .x2+120#64).toNat):Trace s { noAlias:=true } (CODE_ms_hjoin.take 8) S54_PC_ms_hjoin 12 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals exact h
theorem tMkPre0 (s:MachineState) (n:Nat) (h:VM_HI ≤ (s.getReg .x2+120#64).toNat):Trace s {} (CODE_ms_mark.take 1) S54_PC_ms_mark 4 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals exact le_trans (by decide:0x1060 ≤ VM_HI) h
theorem tTw0 (s:MachineState) (n:Nat) (h:VM_HI ≤ (s.getReg .x2+120#64).toNat):Trace s {} (CODE_ms_twins.take 1) S54_PC_ms_twins 4 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals exact le_trans (by decide:0x1060 ≤ VM_HI) h
theorem tNp0 (s:MachineState) (n:Nat) (h:VM_HI ≤ (s.getReg .x2).toNat) (h1:(s.getReg .x2).toNat+144 ≤ MEMORY_BYTES):Trace s { noAlias:=true } (CODE_ms_next_pair.take 4) S54_PC_ms_next_pair 6 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals change VM_HI ≤ (s.getReg .x2+136#64).toNat;rw [BitVec.toNat_add];simp only [BitVec.toNat_ofNat];unfold MEMORY_BYTES at *;omega
theorem tNp3 (s:MachineState) (n:Nat) (h:(s.getReg .x24).toNat+32 ≤ VM_LO):Trace s {} ((CODE_ms_next_pair.drop 10).take 2) (S54_PC_ms_next_pair+40#64) 4 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals change (s.getReg .x24+24#64).toNat < VM_LO;rw [BitVec.toNat_add];simp only [BitVec.toNat_ofNat];unfold VM_LO at *;omega
theorem tLk1 (s:MachineState) (n:Nat) (h:(s.getReg .x8 <<< ((s.getMem (s.getReg .x9+40#64)).toNat % 64)) + s.getReg .x15+s.getReg .x30=BitVec.ofNat 64 n) (h1:n+8 ≤ VM_LO):Trace s { noAlias:=true } ((CODE_ms_link.drop 3).take 9) (S54_PC_ms_link+12#64) 14 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals first | (change ((((s.getReg .x8 <<< ((s.getMem (s.getReg .x9+40#64)).toNat % 64)) + s.getReg .x15+s.getReg .x30)+4#64)+0#64).toNat < VM_LO;rw [BitVec.add_zero,h,← BitVec.ofNat_add,BitVec.toNat_ofNat];unfold VM_LO at *;omega)
theorem tLk2 (s:MachineState) (n:Nat) (h:s.getReg .x6=BitVec.ofNat 64 n) (h1:n+8 ≤ VM_LO):Trace s {} ((CODE_ms_link.drop 12).take 1) (S54_PC_ms_link+48#64) 4 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals change (s.getReg .x6+0#64).toNat < VM_LO;rw [BitVec.add_zero,h,BitVec.toNat_ofNat];unfold VM_LO at *;omega
theorem tLk3 (s:MachineState) (n:Nat) (h:s.getReg .x13+(s.getReg .x28+18446744073709551615#64)*s.getReg .x18=BitVec.ofNat 64 n) (h1:n+24 ≤ VM_LO):Trace s {} ((CODE_ms_link.drop 14).take 7) (S54_PC_ms_link+56#64) 12 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals first | (change ((s.getReg .x13+(s.getReg .x28+18446744073709551615#64)*s.getReg .x18)+16#64).toNat < VM_LO;rw [h,← BitVec.ofNat_add,BitVec.toNat_ofNat];unfold VM_LO at *;omega)
theorem tRd6b (s:MachineState) (n:Nat) (h:s.getReg .x22+((s.getReg .x8 >>> 1) <<< 5)=BitVec.ofNat 64 n) (h1:n+32 ≤ VM_LO):Trace s { noAlias:=true } ((CODE_ms_read.drop 18).take 12) (S54_PC_ms_read+72#64) 16 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals first | (change ((s.getReg .x22+((s.getReg .x8 >>> 1) <<< 5))+8#64).toNat < VM_LO;rw [h,← BitVec.ofNat_add,BitVec.toNat_ofNat];unfold VM_LO at *;omega) | (change ((s.getReg .x22+((s.getReg .x8 >>> 1) <<< 5))+16#64).toNat < VM_LO;rw [h,← BitVec.ofNat_add,BitVec.toNat_ofNat];unfold VM_LO at *;omega) | (change ((s.getReg .x22+((s.getReg .x8 >>> 1) <<< 5))+24#64).toNat < VM_LO;rw [h,← BitVec.ofNat_add,BitVec.toNat_ofNat];unfold VM_LO at *;omega)
theorem tRd0 (s:MachineState) (n:Nat) (h:VM_HI ≤ (s.getReg .x2).toNat) (h1:(s.getReg .x2).toNat+144 ≤ MEMORY_BYTES):Trace s { noAlias:=true } (CODE_ms_read.take 2) S54_PC_ms_read 4 SymState.init := by
 repeat' first | exact True.intro | apply And.intro
 all_goals change VM_HI ≤ (s.getReg .x2+136#64).toNat;rw [BitVec.toNat_add];simp only [BitVec.toNat_ofNat];unfold MEMORY_BYTES at *;omega
end
shrincs_block s54HmmSym:=rawRun { noAlias:=true } (CODE_hash_merge_m.take 9) S54_PC_hash_merge_m 12
theorem s54_hash_merge_m_safe (s:MachineState) (hpc:s.pc=S54_PC_hash_merge_m)
    (kind layer idx1 idx2 step:Nat) (l r:Node)
    (hgp:s.getReg .x3=0x1000#64)
    (hz8:s.getMem 0x1008#64=0#64)
    (hz48:s.getMem 0x1030#64=0#64)
    (hz56:s.getMem 0x1038#64=0#64)
    (hlhi:nodeHiBit l=0) (hrhi:nodeHiBit r=0)
    (ha0:s.getReg .x10=packHdr0 0 kind layer idx1 idx2 step 0)
    (ha2:s.getReg .x12=nodeLo0 l) (ha3:s.getReg .x13=nodeLo1 l)
    (ha5:s.getReg .x15=nodeLo0 r) (ha6:s.getReg .x16=nodeLo1 r) :
    let q:=wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l,r]
    SafeSimRun s54KgImage s (hQuery q) 11 (fun t ans c =>
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x5=0#64 /\ t.getReg .x10=0x1000#64 /\
     t.getReg .x11=64#64 /\ t.getReg .x12=ADDR_HOUT /\
     HoutAt t ans /\ RootInput t (l,r) /\
     t.getMem 0x1000#64=packHdr0 0 kind layer idx1 idx2 step 0 /\
     t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
     RegsPreserved [.x5,.x10,.x11,.x12] s t /\
     MemEqOutside [(0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
     c=⟨11,10+ORACLE_QUERY_RISCV_CYCLES,1,1⟩):=by
 have hst:=symRun_safe_sound (ht:=tHmmSym s 0 hgp) s54HmmSym
  (by have h:=CodeAt.sub codeAt_hash_merge_m 0 9 (by decide +kernel)
      rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54HmmSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hgp]
   dc)
 set u:=s54HmmSym.res.toState s with hu
 have hupc:u.pc=S54_PC_hash_merge_m+W64 (4*9):=rfl
 have hf:fetch s54KgImage u=some (.base .ECALL) :=
  (CodeAt.fetch_at codeAt_hash_merge_m 9 0x73#32 rfl u hupc).trans decode_ecall
 have hu5:u.getReg .x5=0#64:=rfl
 have hu10:u.getReg .x10=0x1000#64:=by
  simp only [hu,Result.toState,SGR,s54HmmSym.res,RegFile.get,E.eval,hgp]
 have hu11:u.getReg .x11=64#64:=rfl
 have hu12:u.getReg .x12=ADDR_HOUT:=by
  simp only [hu,Result.toState,SGR,s54HmmSym.res,RegFile.get,E.eval,hgp];dc
 have hva:hashArgumentsValid u=true :=
  hashArgumentsValid_of u 0x1000#64 ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by dc) (by dc) (by dc) (by dc)
 have hsh:SafeHash u:=⟨Or.inl (by rw [hu10,hu11];dc),Or.inl (by rw [hu12];dc)⟩
 have hhi0:hiMaskOf [l,r]=0:=by rw [hiMaskOf_pair,hlhi,hrhi]
 have hbuf:∀ w < 8,u.getMem (0x1000#64+W64 (8*w)) =
     if w=0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [l,r])
     else if w=1 then 0#64
     else nodesPayloadWord [l,r] (w - 2):=by
  intro w hw
  interval_cases w <;>
   simp only [hu,Result.toState,SGM,s54HmmSym.res,memEval,Addr.eval,E.eval,
    hgp,hhi0,TAG_CIRCUIT,nodesPayloadWord] <;>
   first | exact ha0 | exact hz8 | exact ha2 | exact ha3 | exact ha5 | exact ha6 | exact hz48 | exact hz56
 have hq:hashInput u=wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l,r]:=by
  unfold wireCircuit
  apply hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by dc) (by dc)
  intro w hw
  simpa [Nat.mul_comm] using hbuf w hw
 have hmout:MemEqOutside [(0x1000,0x1008),(0x1010,0x1030)] s u:=by
  intro a ha
  have ha0':=ha (0x1000,0x1008) (by simp)
  have ha1':=ha (0x1010,0x1030) (by simp)
  dsimp only at ha0' ha1'
  rw [hu,Result.toState,SGM,memEval_eq_of_ne]
  intro kv hkv
  simp only [s54HmmSym.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
   (simp only [Addr.eval,E.eval,hgp];rintro rfl;simp only [BVA,BVO] at ha0' ha1' ⊢;om)
 have hregs:RegsPreserved [.x5,.x10,.x11,.x12] s u:=SymState.regsPreserved rfl s _
 have hstep:SafeSimRun s54KgImage u (hQuery (wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l,r])) 2
     (fun t ans c =>
      t.pc=s.getReg .x1 &&& ~~~1#64 /\
      t.getReg .x5=0#64 /\ t.getReg .x10=0x1000#64 /\
      t.getReg .x11=64#64 /\ t.getReg .x12=ADDR_HOUT /\
      HoutAt t ans /\ RootInput t (l,r) /\
      t.getMem 0x1000#64=packHdr0 0 kind layer idx1 idx2 step 0 /\
      t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
      RegsPreserved [.x5,.x10,.x11,.x12] s t /\
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
      c=⟨2,1+ORACLE_QUERY_RISCV_CYCLES,1,1⟩):=by
  refine SafeSimRun.then_steps_var (M:=1) (SafeSimRun.of_hash hf hu5 hva hsh hq ⟨by rw [hupc];dc,fun _ => hu12⟩) ?_
  rintro v ans c1 ⟨rfl,rfl⟩ _
  have hvpc:(writeHash u ans).pc=S54_PC_hash_merge_m+W64 (4*10):=by
   change u.pc+4#64=_;rw [hupc];dc
  have hret:=SafeSteps.of_ret codeAt_hash_merge_m 10 rfl (writeHash u ans) hvpc
  have hw:=writeHash_getMem_words u ans;rw [hu12] at hw
  refine ⟨1,1,_,le_rfl,hret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64=_
    rw [writeHash_getReg,hregs .x1 (by dc)]
  · rw [MGR,writeHash_getReg,hu5]
  · rw [MGR,writeHash_getReg,hu10]
  · rw [MGR,writeHash_getReg,hu11]
  · rw [MGR,writeHash_getReg,hu12]
  · intro i hi
    rw [MGM]
    interval_cases i
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2
  · refine ⟨?_,?_,?_,?_⟩
    · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
      simpa [hhi0,nodesPayloadWord] using hbuf 2 (by dc)
    · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
      simpa [hhi0,nodesPayloadWord] using hbuf 3 (by dc)
    · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
      simpa [hhi0,nodesPayloadWord] using hbuf 4 (by dc)
    · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
      simpa [hhi0,nodesPayloadWord] using hbuf 5 (by dc)
  · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
    simpa [hhi0] using hbuf 0 (by dc)
  · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
    exact (hmout _ (by intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl | rfl <;> dc)).trans hz8
  · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
    exact (hmout _ (by intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl | rfl <;> dc)).trans hz48
  · rw [MGM,writeHash_getMem_ne u ans _ (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc) (by rw [hu12];dc)]
    exact (hmout _ (by intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl | rfl <;> dc)).trans hz56
  · intro r hr;rw [MGR,writeHash_getReg];exact hregs r hr
  · intro a ha
    have h1:=ha (0x1000,0x1008) (by simp)
    have h2:=ha (0x1010,0x1030) (by simp)
    have h3:=ha (0x1040,0x1060) (by simp)
    dsimp only at h1 h2 h3
    rw [MGM,writeHash_getMem_ne u ans a]
    · exact hmout a (by
       intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
       rcases hr with rfl | rfl <;> assumption)
    all_goals (rw [hu12];intro heq;have htn:=congrArg BitVec.toNat heq;simp [ADDR_HOUT] at htn;om)
  · simp [ExecCost.add,wireCircuit,mkQuery_blocks];om
 refine SafeSimRun.conseq (SafeSimRun.steps_then hst hstep) (by have:s54HmmSym.res.steps=9:=rfl;rw [this]) ?_
 rintro t ans c ⟨c2,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,rfl⟩,_,rfl⟩ _
 refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,?_⟩
 simp [ExecCost.add,s54HmmSym.res]
 om
shrincs_block s54HtipA:=rawRun {} (CODE_ms_htip.take 3) S54_PC_ms_htip 6
shrincs_block s54HtipB:=rawRun {} ((CODE_ms_htip.drop 3).take 1) (S54_PC_ms_htip+12#64) 4
shrincs_block s54HtipC:=rawRun { noAlias:=true } ((CODE_ms_htip.drop 4).take 10) (S54_PC_ms_htip+16#64) 16
theorem s54_ms_htip_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_htip)
    (nds:List (List Node)) (i n:Nat)
    (hlo:412 ≤ i) (hhi:i < 824) (hn:n < 128)
    (hgp:s.getReg .x3=0x1000#64)
    (hs0:s.getReg .x8=W64 i)
    (hs9:s.getReg .x25=W64 n)
    (hstg:TipStaged128 s nds) :
    let lf:=ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical 3 i
    let q:=wireFoldLeaf 3 0 lf n (nds.getD lf [])
    SafeSimRun s54KgImage s (hQuery q) 26 (fun t ans c =>
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
     t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
     t.getReg .x12=0#64 /\
     TipStaged128 t nds /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s t /\
     MemEqOutside [(0x70000+128*lf,0x70000+128*lf+8),(0x1040,0x1060)] s t /\
     c.steps ≤ 26 /\ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES+28 /\ c.blocks=1 /\ c.calls=1):=by
 set lf:=ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical 3 i with hlf_def
 have hlf_eq:lf=if i < 512 then i - 100 else i - 512:=by
  unfold lf ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical
  change (if i < 512 then 312+(i - 412) else i - 512)=_
  split <;> om
 have hlf_lt:lf < 412:=by rw [hlf_eq];split_ifs <;> om
 obtain ⟨hlen,hz8,hnds,h64⟩:=hstg lf hlf_lt
 have hA:=symRun_safe_sound s54HtipA
  (by have h:=CodeAt.sub codeAt_ms_htip 0 3 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 set u1:=s54HtipA.res.toState s with hu1
 have rA:RegsPreserved [.x10,.x11] s u1:=SymState.regsPreserved rfl s _
 have mA:∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 obtain ⟨u2,k2,hk2,st2,p2,a0_2,r2,m2⟩ :
     ∃ u2 k2,k2 ≤ 4 /\ SafeSteps s54KgImage s k2 k2 u2 /\
      u2.pc=S54_PC_ms_htip+16#64 /\ u2.getReg .x10=W64 lf /\
      RegsPreserved [.x10,.x11] s u2 /\ (∀ a,u2.getMem a=s.getMem a):=by
  by_cases h512:i < 512
  · have hult:BitVec.ult (s.getReg .x8) 512#64=true:=by
     rw [hs0];simp [BitVec.ult,BVN (by om:i < 2 ^ 64)];om
    have pu1:u1.pc=S54_PC_ms_htip+12#64:=by
     simp only [hu1,Result.toState,SPC,s54HtipA.res,E.eval,CmpOp.eval,hult]
     rfl
    have hB:=symRun_safe_sound s54HtipB (CodeAt.sub codeAt_ms_htip 3 1 (by decide +kernel)) u1 pu1 trivial
    refine ⟨s54HtipB.res.toState u1,4,le_rfl,(hA.trans hB).of_eq rfl rfl,rfl,?_,
     rA.trans (SymState.regsPreserved (clob:=[.x10]) (by dc) u1 _) (by dc) (by dc),
     fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (mA a)⟩
    simp only [Result.toState,SGR,s54HtipB.res,RegFile.get,E.eval,BinOp.eval,
     rA .x8 (by dc),hs0,hlf_eq,if_pos h512]
    apply BVE
    rw [BVA,BVN (by om),BVN (by om)]
    simp only [BVO];om
  · have hult:BitVec.ult (s.getReg .x8) 512#64=false:=by
     rw [hs0];simp [BitVec.ult,BVN (by om:i < 2 ^ 64)];om
    have pu1:u1.pc=S54_PC_ms_htip+16#64:=by
     simp only [hu1,Result.toState,SPC,s54HtipA.res,E.eval,CmpOp.eval,hult]
     rfl
    refine ⟨u1,3,by om,hA,pu1,?_,rA,mA⟩
    simp only [hu1,Result.toState,SGR,s54HtipA.res,RegFile.get,E.eval,BinOp.eval,
     hs0,hlf_eq,if_neg h512]
    apply BVE
    rw [BVA,BVN (by om),BVN (by om)]
    simp only [BVO];om
 have hdest:(u2.getReg .x10 <<< 7)+0x70000#64=W64 (0x70000+128*lf):=by
  rw [a0_2,bv_shl_ofNat_64 (by dc) (by om),BitVec.add_comm,← BitVec.ofNat_add]
  congr 1;om
 have hC:=symRun_safe_sound s54HtipC (CodeAt.sub codeAt_ms_htip 4 10 (by decide +kernel)) u2 p2 (by
  simp only [Result.obligsSafe,s54HtipC.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
   show (7#64:Word).toNat % 64=7 from rfl]
  refine ⟨?_,?_⟩
  · rw [hdest];exact ok_lo (by om) (by unfold VM_LO;om)
  · rw [show (458816#64:Word)=458752#64+64#64 from rfl,← BitVec.add_assoc,hdest,
     show (64#64:Word)=W64 64 from rfl,← BitVec.ofNat_add]
    exact ok_lo (by om) (by unfold VM_LO;om))
 set u3:=s54HtipC.res.toState u2 with hu3
 have hpc3:u3.pc=S54_PC_ms_htip+W64 (4*14):=rfl
 have hf:fetch s54KgImage u3=some (.base .ECALL) :=
  (CodeAt.fetch_at codeAt_ms_htip 14 0x73#32 rfl u3 hpc3).trans decode_ecall
 have hu3_5:u3.getReg .x5=0#64:=rfl
 have hu3_10:u3.getReg .x10=W64 (0x70000+128*lf):=by
  simp only [hu3,Result.toState,SGR,s54HtipC.res,RegFile.get,E.eval,BinOp.eval,
   show (7#64:Word).toNat % 64=7 from rfl]
  exact hdest
 have hu3_11:u3.getReg .x11=64#64:=rfl
 have hu3_12:u3.getReg .x12=ADDR_HOUT:=by
  simp only [hu3,Result.toState,SGR,s54HtipC.res,RegFile.get,E.eval,BinOp.eval,
   r2 .x3 (by dc),hgp]
  dc
 have hva:hashArgumentsValid u3=true :=
  hashArgumentsValid_of u3 (W64 (0x70000+128*lf)) ADDR_HOUT 1
   hu3_10 hu3_11 hu3_12 le_rfl (by rw [BVN (by om)];om)
   (by rw [BVN (by om)];unfold MEMORY_BYTES;om) (by dc) (by dc)
 have hsh:SafeHash u3:=by
  refine ⟨Or.inl ?_,Or.inl ?_⟩
  · rw [hu3_10,hu3_11,BVN (by om)];simp only [BVO];unfold VM_LO;om
  · rw [hu3_12];dc
 have rC:RegsPreserved [.x5,.x6,.x10,.x11,.x12] u2 u3:=SymState.regsPreserved rfl u2 _
 have r23:RegsPreserved [.x5,.x6,.x10,.x11,.x12] s u3:=r2.trans rC (by dc) (by dc)
 have hm3:∀ a,u3.getMem a =
     if a=W64 (0x70000+128*lf) then
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 n (hiMaskOf (nds.getD lf []))
     else s.getMem a:=by
  intro a
  simp only [hu3,Result.toState,SGM,s54HtipC.res,memEval,Addr.eval,E.eval,
   BinOp.eval,show (7#64:Word).toNat % 64=7 from rfl,show (33#64:Word).toNat % 64=33 from rfl,
   hdest,BVZ,m2]
  split_ifs with ha
  · rw [show (458816#64:Word)=458752#64+64#64 from rfl,← BitVec.add_assoc,hdest,
     show (64#64:Word)=W64 64 from rfl,← BitVec.ofNat_add,h64,r2 .x25 (by dc),hs9]
    exact packHdr0_wotsLeaf_or_nonce lf n (hiMaskOf (nds.getD lf [])) (by om) hn
     (lt_of_lt_of_le (hiMaskOf_lt_pow _) (by rw [hlen];dc))
  · rfl
 have hq:hashInput u3=wireFoldLeaf 3 0 lf n (nds.getD lf []):=by
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery u3 (W64 (0x70000+128*lf)) 1 le_rfl _ hu3_10 hu3_11
   (by rw [BVN (by om)];om)
   (by rw [BVN (by om)];om)
  intro w hw
  rw [← BitVec.ofNat_add,hm3]
  have hne:∀ k,0 < k -> k < 8 ->
      W64 (0x70000+128*lf+8*k) ≠ W64 (0x70000+128*lf):=by
   intro k hk1 hk2 he
   have:=congrArg BitVec.toNat he
   rw [BVN (by om),BVN (by om)] at this;om
  have hnl0:nodeLo0 0#129=0#64:=by dc
  have hnl1:nodeLo1 0#129=0#64:=by dc
  interval_cases w
  · simp
  · rw [if_neg (hne 1 (by dc) (by dc))];exact hz8
  · rw [if_neg (hne 2 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*2)=W64 (0x70000+128*lf+16+16*0) from congrArg (W64) (by om)]
    have hk:=hnds 0 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[0]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.1.trans hnl0
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.1
  · rw [if_neg (hne 3 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*3)=W64 (0x70000+128*lf+24+16*0) from congrArg (W64) (by om)]
    have hk:=hnds 0 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[0]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.2.trans hnl1
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.2
  · rw [if_neg (hne 4 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*4)=W64 (0x70000+128*lf+16+16*1) from congrArg (W64) (by om)]
    have hk:=hnds 1 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[1]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.1.trans hnl0
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.1
  · rw [if_neg (hne 5 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*5)=W64 (0x70000+128*lf+24+16*1) from congrArg (W64) (by om)]
    have hk:=hnds 1 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[1]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.2.trans hnl1
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.2
  · rw [if_neg (hne 6 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*6)=W64 (0x70000+128*lf+16+16*2) from congrArg (W64) (by om)]
    have hk:=hnds 2 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[2]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.1.trans hnl0
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.1
  · rw [if_neg (hne 7 (by dc) (by dc))]
    rw [show W64 (0x70000+128*lf+8*7)=W64 (0x70000+128*lf+24+16*2) from congrArg (W64) (by om)]
    have hk:=hnds 2 (by dc)
    simp only [nodesPayloadWord,List.getD_eq_getElem?_getD] at hk ⊢
    cases h:(nds[lf]?.getD [])[2]? with
    | none => simp only [h,Option.getD_none] at hk;exact hk.2.trans hnl1
    | some nd => simp only [h,Option.getD_some] at hk ⊢;exact hk.2
 have hstep:SafeSimRun s54KgImage u3 (hQuery (wireFoldLeaf 3 0 lf n (nds.getD lf []))) 12
     (fun t ans c =>
      t.pc=s.getReg .x1 &&& ~~~1#64 /\
      t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
      t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
      t.getReg .x12=0#64 /\
      TipStaged128 t nds /\
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s t /\
      MemEqOutside [(0x70000+128*lf,0x70000+128*lf+8),(0x1040,0x1060)] s t /\
      c.steps ≤ 12 /\ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES+14 /\ c.blocks=1 /\ c.calls=1):=by
  refine SafeSimRun.then_steps_var (M:=11) (SafeSimRun.of_hash hf hu3_5 hva hsh hq ⟨by rw [hpc3];dc,fun _ => hu3_12⟩) ?_
  rintro v ans c1 ⟨rfl,rfl⟩ _
  have hvpc:(writeHash u3 ans).pc=S54_PC_hout_nodem:=by
   change u3.pc+4#64=_;rw [hpc3];dc
  have hw:=writeHash_getMem_words u3 ans;rw [hu3_12] at hw
  obtain ⟨t,st_nm,pt,t10,t11,t12,r_nm,m_nm⟩ :=
   s54_hout_nodem_safe (writeHash u3 ans) hvpc ans (by rw [writeHash_getReg,hu3_12])
    hw.1 hw.2.1 hw.2.2.1
  refine ⟨11,14,t,le_rfl,st_nm,?_,t10,t11,t12,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pt,writeHash_getReg,r23 .x1 (by dc)]
  · apply hstg.frame
    intro a ha1 ha2 hmod
    rw [m_nm,writeHash_getMem_ne u3 ans (W64 a)]
    · rw [hm3,if_neg]
      intro he
      have:=congrArg BitVec.toNat he
      rw [BVN (by om),BVN (by om)] at this
      om
    all_goals (rw [hu3_12];intro heq;have htn:=congrArg BitVec.toNat heq;rw [BVN (by om)] at htn;simp [ADDR_HOUT] at htn;om)
  · intro r hr
    by_cases h5r:r=.x5
    · subst h5r;exact False.elim (hr (by dc))
    · rw [r_nm r (fun h => hr (List.mem_cons_of_mem _ h)),writeHash_getReg]
      exact r23 r (fun h => hr (by simp only [List.mem_cons] at h ⊢;rcases h with rfl | h;exact Or.inl rfl;rcases h with rfl | h;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr (Or.inr h))))
  · intro a ha
    have ha_l:=ha (0x70000+128*lf,0x70000+128*lf+8) (by simp)
    have ha_o:=ha (0x1040,0x1060) (by simp)
    dsimp only at ha_l ha_o
    rw [m_nm,writeHash_getMem_ne u3 ans a]
    · rw [hm3,if_neg (by rintro rfl;rw [BVN (by om)] at ha_l;om)]
    all_goals (rw [hu3_12];intro heq;have:=congrArg BitVec.toNat heq;simp [ADDR_HOUT] at this;om)
  · simp [ExecCost.add]
  · simp [ExecCost.add,wireCircuit,wireFoldLeaf,mkQuery_blocks]
  · simp [ExecCost.add,wireCircuit,wireFoldLeaf,mkQuery_blocks]
  · simp [ExecCost.add]
 refine SafeSimRun.conseq (SafeSimRun.steps_then (st2.trans hC) hstep) (by have:s54HtipC.res.steps=10:=rfl;rw [this];om) ?_
 rintro t ans c ⟨c2,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩,_,rfl⟩ _
 refine ⟨h1,h2,h3,h4,h5,h6,h7,?_,?_,?_,?_⟩ <;>
  (simp [ExecCost.add,s54HtipC.res] at *;try om)
shrincs_block s54FixCapA:=rawRun {} (CODE_ms_fix_cap.take 2) S54_PC_ms_fix_cap 4
shrincs_block s54FixCapB:=rawRun {} ((CODE_ms_fix_cap.drop 2).take 1) (S54_PC_ms_fix_cap+8#64) 4
theorem s54_ms_fix_cap_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_fix_cap)
    (i:Nat) (hi:i < 2 ^ 64)
    (hs0:s.getReg .x8=W64 i) (hs7:s.getReg .x23=206#64)
    (hok:i < 206 -> safeAccessValid (s.getReg .x9+16#64) 8=true) :
    ∃ t k,k ≤ 4 /\ SafeSteps s54KgImage s k k t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x5=(if i < 206 then s.getMem (s.getReg .x9+16#64) else 13#64) /\
     RegsPreserved [.x5] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have hA:=symRun_safe_sound s54FixCapA
  (by have h:=CodeAt.sub codeAt_ms_fix_cap 0 2 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 set u:=s54FixCapA.res.toState s with hu
 have rA:RegsPreserved [.x5] s u:=SymState.regsPreserved rfl s _
 have mA:∀ a,u.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 by_cases hlt:i < 206
 · have hult:BitVec.ult (s.getReg .x8) (s.getReg .x23)=true:=by
    rw [hs0,hs7];simp [BitVec.ult,BVN hi];om
   have pu:u.pc=S54_PC_ms_fix_cap+8#64:=by
    simp only [hu,Result.toState,SPC,s54FixCapA.res,E.eval,CmpOp.eval,hult];rfl
   have hB:=symRun_safe_sound s54FixCapB (CodeAt.sub codeAt_ms_fix_cap 2 1 (by decide +kernel)) u pu (by
    simp only [Result.obligsSafe,s54FixCapB.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     rA .x9 (by dc)]
    exact hok hlt)
   set v:=s54FixCapB.res.toState u with hv
   have rB:RegsPreserved [.x5] u v:=SymState.regsPreserved rfl u _
   have hret:=SafeSteps.of_ret codeAt_ms_fix_cap 3 rfl v rfl
   refine ⟨_,4,le_rfl,((hA.trans hB).trans hret).of_eq rfl rfl,?_,?_,?_,?_⟩
   · change v.getReg .x1 &&& ~~~1#64=_;rw [rB .x1 (by dc),rA .x1 (by dc)]
   · rw [if_pos hlt];simp only [MGR,hv,Result.toState,SGR,
      s54FixCapB.res,RegFile.get,E.eval,BinOp.eval,rA .x9 (by dc),mA]
   · intro r hr;rw [MGR]
     exact (rB r hr).trans (rA r hr)
   · intro a;rw [MGM];exact (SymState.memEq_of_nil rfl u _ a).trans (mA a)
 · have hult:BitVec.ult (s.getReg .x8) (s.getReg .x23)=false:=by
    rw [hs0,hs7];simp [BitVec.ult,BVN hi];om
   have pu:u.pc=S54_PC_ms_fix_cap+W64 (4*3):=by
    simp only [hu,Result.toState,SPC,s54FixCapA.res,E.eval,CmpOp.eval,hult];rfl
   have hret:=SafeSteps.of_ret codeAt_ms_fix_cap 3 rfl u pu
   refine ⟨_,3,by om,(hA.trans hret).of_eq rfl rfl,?_,?_,?_,?_⟩
   · change u.getReg .x1 &&& ~~~1#64=_;rw [rA .x1 (by dc)]
   · rw [if_neg hlt];rfl
   · intro r hr;rw [MGR];exact rA r hr
   · intro a;rw [MGM];exact mA a
shrincs_block s54ResA:=rawRun {} (CODE_ms_res.take 2) S54_PC_ms_res 4
shrincs_block s54ResB:=rawRun {} ((CODE_ms_res.drop 2).take 11) (S54_PC_ms_res+8#64) 24
private theorem mod_mul_hi64 (lo hi m k:Nat) (hm:0 < m) (hk:k=2 ^ 64 % m) :
    (lo % m+(hi % m)*k) % m=(lo+hi*2 ^ 64) % m:=by
 rw [hk,Nat.add_mod (lo % m),Nat.mod_mod,Nat.mul_mod (hi % m),Nat.mod_mod,
  ← Nat.mul_mod,← Nat.add_mod]
 rw [Nat.add_mod,Nat.mul_mod hi (2 ^ 64 % m),Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
private theorem node_toNat_lt_of_hi0 {v:Node} (hv:nodeHiBit v=0):v.toNat < 2 ^ 128:=by
 simp only [nodeHiBit,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hv
 have:=v.isLt
 split_ifs at hv <;> om
theorem s54_ms_res_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_res)
    (ptr m k:Nat) (v:Node) (hm1:1 ≤ m) (hm20:m ≤ 2 ^ 20) (hk_lt:k < m)
    (hp8:ptr % 8=0) (hp_hi:ptr+16 ≤ VM_LO)
    (ht0:s.getReg .x5=W64 ptr)
    (ht6:s.getReg .x31=0#64 \/ s.getReg .x31=W64 (m+k*2 ^ 32))
    (hz:s.getReg .x31=0#64 -> m=1)
    (hnz:s.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % m)
    (hv0:s.getMem (W64 ptr)=nodeLo0 v)
    (hv1:s.getMem (W64 (ptr+8))=nodeLo1 v)
    (hvhi:nodeHiBit v=0) :
    ∃ t kst cyc,kst ≤ 14 /\ cyc ≤ 34 /\ SafeSteps s54KgImage s kst cyc t /\
     t.pc=s.getReg .x7 &&& ~~~1#64 /\
     t.getReg .x30=W64 (8*(v.toNat % m)) /\
     RegsPreserved [.x6,.x28,.x29,.x30] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hA:=symRun_safe_sound s54ResA
  (by have h:=CodeAt.sub codeAt_ms_res 0 2 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 set u:=s54ResA.res.toState s with hu
 have rA:RegsPreserved [.x30] s u:=SymState.regsPreserved rfl s _
 have mA:∀ a,u.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 by_cases h0:s.getReg .x31=0#64
 · have hm_one:m=1:=hz h0
   have pu:u.pc=S54_PC_ms_res+W64 (4*13):=by
    simp only [hu,Result.toState,SPC,s54ResA.res,E.eval,CmpOp.eval,h0];rfl
   have hret:=s54_ret_t2_safe codeAt_ms_res 13 rfl u pu
   refine ⟨_,3,3,by om,by om,(hA.trans hret).of_eq rfl rfl,
    by change u.getReg .x7 &&& ~~~1#64=_;rw [rA .x7 (by dc)],
    by rw [hm_one,Nat.mod_one,Nat.mul_zero,MGR];rfl,
    fun r hr => (MGR ..).trans (rA r (by simp at hr ⊢;tauto)),
    fun a => (MGM ..).trans (mA a)⟩
 · have ht6':s.getReg .x31=W64 (m+k*2 ^ 32):=by
    rcases ht6 with h | h
    · exact absurd h h0
    · exact h
   have hk_eq:k=2 ^ 64 % m:=hnz h0
   have pu:u.pc=S54_PC_ms_res+8#64:=by
    simp only [hu,Result.toState,SPC,s54ResA.res,E.eval,CmpOp.eval,
     beq_iff_eq,h0,ite_false]
    rfl
   have hmask32:((W64 (m+k*2 ^ 32) <<< 32) >>> 32)=W64 m:=by
    apply BVE
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BVN (by om),
     BVN (by om),Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    om
   have hB:=symRun_safe_sound s54ResB (CodeAt.sub codeAt_ms_res 2 11 (by decide +kernel)) u pu (by
    simp only [Result.obligsSafe,s54ResB.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     BinOp.eval,rA .x5 (by dc),ht0,rA .x31 (by dc),ht6',
     show (32#64:Word).toNat % 64=32 from rfl,hmask32]
    have hm_ne:W64 m ≠ 0#64:=fun he => by
     have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;simp at this;om
    repeat (first
     | exact hm_ne
     | exact ok_lo hp8 (by om)
     | (rw [← BitVec.ofNat_add];exact ok_lo (by om) (by om))
     | refine ⟨?_,?_⟩))
   set v_st:=s54ResB.res.toState u with hv_st
   have rB:RegsPreserved [.x6,.x28,.x29,.x30] u v_st:=SymState.regsPreserved rfl u _
   have hret:=s54_ret_t2_safe codeAt_ms_res 13 rfl v_st rfl
   have hlo_hi:v.toNat=(nodeLo0 v).toNat+(nodeLo1 v).toNat*2 ^ 64:=by
    have hlt:v.toNat < 2 ^ 128:=node_toNat_lt_of_hi0 hvhi
    have h0':(nodeLo0 v).toNat=v.toNat % 2 ^ 64:=by
     simp only [nodeLo0,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.div_one]
    have h1':(nodeLo1 v).toNat=v.toNat / 2 ^ 64:=by
     simp only [nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
     exact NML (by om)
    rw [h0',h1'];om
   have hres_eq:v_st.getReg .x30=W64 (8*(v.toNat % m)):=by
    have hshr32:(W64 (m+k*2 ^ 32) >>> 32:Word)=W64 k:=by
     apply BVE
     rw [BitVec.toNat_ushiftRight,BVN (by om),BVN (by om),
      Nat.shiftRight_eq_div_pow]
     om
    have hm_ne:W64 m ≠ 0#64:=fun he => by
     have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;simp at this;om
    have hm_beq:(W64 m == 0#64)=false:=beq_false_of_ne hm_ne
    have hvm:v.toNat % m < m:=Nat.mod_lt v.toNat (by om)
    simp only [hv_st,Result.toState,SGR,s54ResB.res,RegFile.get,E.eval,
     BinOp.eval,BVZ,rA .x5 (by dc),ht0,rA .x31 (by dc),ht6',mA,
     ← BitVec.ofNat_add,hv0,hv1,
     show (32#64:Word).toNat % 64=32 from rfl,
     show (3#64:Word).toNat % 64=3 from rfl,hmask32,hshr32,rv64_remu,hm_beq,
     Bool.false_eq_true,ite_false]
    apply BVE
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_mul,BVA,
     BitVec.toNat_umod,BVN (by om:m < 2 ^ 64),
     BVN (by om:k < 2 ^ 64),
     BVN (by om:8*(v.toNat % m) < 2 ^ 64)]
    have hm1_bound:(nodeLo1 v).toNat % m*k < m*m:=by
     nlinarith [Nat.mod_lt (nodeLo1 v).toNat hm1]
    have hsq:m*m ≤ 2 ^ 40:=calc
     m*m ≤ 2 ^ 20*2 ^ 20:=Nat.mul_le_mul hm20 hm20
     _=2 ^ 40:=by norm_num
    have hm0_bound:(nodeLo0 v).toNat % m < m:=Nat.mod_lt _ hm1
    have hsum_lt:(nodeLo0 v).toNat % m+(nodeLo1 v).toNat % m*k < 2 ^ 64:=by om
    have hprod_lt:(nodeLo1 v).toNat % m*k < 2 ^ 64:=by om
    rw [NML hprod_lt,NML hsum_lt,
     mod_mul_hi64 _ _ m k hm1 hk_eq,← hlo_hi,Nat.shiftLeft_eq,
     NML (by om:v.toNat % m*2 ^ 3 < 2 ^ 64),show (2:Nat) ^ 3=8 from rfl,
     Nat.mul_comm _ 8]
   have hsA:s54ResA.res.steps ≤ 2:=by dc
   have hsB:s54ResB.res.steps ≤ 11:=by dc
   have hcA:s54ResA.res.cycles ≤ 2:=by dc
   have hcB:s54ResB.res.cycles ≤ 31:=by dc
   refine ⟨_,s54ResA.res.steps+s54ResB.res.steps+1,
    s54ResA.res.cycles+s54ResB.res.cycles+1,
    by om,by om,
    ((hA.trans hB).trans hret).of_eq rfl rfl,
    by change v_st.getReg .x7 &&& ~~~1#64=_;rw [rB .x7 (by dc),rA .x7 (by dc)],
    by rw [MGR];exact hres_eq,
    fun r hr => (MGR ..).trans ((rB r hr).trans (rA r (by simp at hr ⊢;tauto))),
    fun a => (MGM ..).trans ((SymState.memEq_of_nil rfl u _ a).trans (mA a))⟩
shrincs_block s54UbHeadSym:=rawRun {} (CODE_ms_ub_head.take 4) S54_PC_ms_ub_head 6
theorem s54_ms_ub_head_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_ub_head)
    (hok104:safeAccessValid (s.getReg .x9+104#64) 8=true)
    (hok120:safeAccessValid (s.getReg .x9+120#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 5 5 t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x5=(s.getReg .x28 <<< ((s.getMem (s.getReg .x9+104#64)).toNat % 64)) +
      s.getMem (s.getReg .x9+120#64) /\
     RegsPreserved [.x5,.x6,.x7] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have h1:=symRun_safe_sound s54UbHeadSym
  (by have h:=CodeAt.sub codeAt_ms_ub_head 0 4 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54UbHeadSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
    show signExtend12 104#12=104#64 from rfl,show signExtend12 120#12=120#64 from rfl]
   exact ⟨hok120,hok104⟩)
 set u:=s54UbHeadSym.res.toState s with hu
 have hret:=SafeSteps.of_ret codeAt_ms_ub_head 4 rfl u rfl
 have r1:RegsPreserved [.x5,.x6,.x7] s u:=SymState.regsPreserved rfl s _
 refine ⟨_,(h1.trans hret).of_eq rfl rfl,
  by change u.getReg .x1 &&& ~~~1#64=_;rw [r1 .x1 (by dc)],
  by simp only [MGR,hu,Result.toState,SGR,
       s54UbHeadSym.res,RegFile.get,E.eval,BinOp.eval,
       show signExtend12 104#12=104#64 from rfl,show signExtend12 120#12=120#64 from rfl],
  fun r hr => (MGR ..).trans (r1 r hr),
  fun a => (MGM ..).trans (SymState.memEq_of_nil rfl s _ a)⟩
shrincs_block s54BaseSym:=rawRun {} (CODE_ms_base.take 4) S54_PC_ms_base 6
theorem s54_ms_base_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_base)
    (hok0:safeAccessValid (s.getReg .x9) 8=true)
    (hok8:safeAccessValid (s.getReg .x9+8#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 5 8 t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x13=s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9) /\
     RegsPreserved [.x5,.x6,.x13] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have h1:=symRun_safe_sound s54BaseSym
  (by have h:=CodeAt.sub codeAt_ms_base 0 4 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54BaseSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact ⟨hok0,hok8⟩)
 set u:=s54BaseSym.res.toState s with hu
 have hret:=SafeSteps.of_ret codeAt_ms_base 4 rfl u rfl
 have r1:RegsPreserved [.x5,.x6,.x13] s u:=SymState.regsPreserved rfl s _
 refine ⟨_,(h1.trans hret).of_eq rfl rfl,
  by change u.getReg .x1 &&& ~~~1#64=_;rw [r1 .x1 (by dc)],
  rfl,fun r hr => (MGR ..).trans (r1 r hr),
  fun a => (MGM ..).trans (SymState.memEq_of_nil rfl s _ a)⟩
shrincs_block s54KidsSym:=rawRun {} (CODE_ms_kids.take 10) S54_PC_ms_kids 12
theorem s54_ms_kids_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_kids)
    (hs2:s.getReg .x18=24#64)
    (hok64:safeAccessValid (s.getReg .x9+64#64) 8=true)
    (hok72:safeAccessValid (s.getReg .x9+72#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 11 20 t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x10 =
      ((s.getReg .x8 <<< 1)*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64)) +
       s.getReg .x10*24#64 /\
     t.getReg .x11 =
      ((s.getReg .x8 <<< 1)*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64)) +
       s.getReg .x11*24#64+s.getMem (s.getReg .x9+72#64) /\
     RegsPreserved [.x6,.x10,.x11,.x28,.x29] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have h1:=symRun_safe_sound s54KidsSym
  (by have h:=CodeAt.sub codeAt_ms_kids 0 10 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54KidsSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]
   exact ⟨hok64,hok72⟩)
 set u:=s54KidsSym.res.toState s with hu
 have hret:=SafeSteps.of_ret codeAt_ms_kids 10 rfl u rfl
 have r1:RegsPreserved [.x6,.x10,.x11,.x28,.x29] s u:=SymState.regsPreserved rfl s _
 refine ⟨_,(h1.trans hret).of_eq rfl rfl,
  by change u.getReg .x1 &&& ~~~1#64=_;rw [r1 .x1 (by dc)],
  by simp only [MGR,hu,Result.toState,SGR,
       s54KidsSym.res,RegFile.get,E.eval,BinOp.eval,hs2,show (1#64:Word).toNat % 64=1 from rfl],
  by simp only [MGR,hu,Result.toState,SGR,
       s54KidsSym.res,RegFile.get,E.eval,BinOp.eval,hs2,show (1#64:Word).toNat % 64=1 from rfl],
  fun r hr => (MGR ..).trans (r1 r hr),
  fun a => (MGM ..).trans (SymState.memEq_of_nil rfl s _ a)⟩
shrincs_block s54HjPre:=rawRun { noAlias:=true } (CODE_ms_hjoin.take 8) S54_PC_ms_hjoin 12
shrincs_block s54HjPost:=rawRun {} ((CODE_ms_hjoin.drop 9).take 1) (S54_PC_ms_hjoin+36#64) 4
theorem s54_ms_hjoin_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_hjoin)
    (kind layer idx1 idx2 step:Nat) (l r:Node)
    (hgp:s.getReg .x3=0x1000#64)
    (hz8:s.getMem 0x1008#64=0#64) (hz48:s.getMem 0x1030#64=0#64) (hz56:s.getMem 0x1038#64=0#64)
    (hlhi:nodeHiBit l=0) (hrhi:nodeHiBit r=0)
    (hsp:safeAccessValid (s.getReg .x2+120#64) 8=true)
    (hsp_hi:0x1060 ≤ (s.getReg .x2+120#64).toNat)
    (hsp_lo:(s.getReg .x2+120#64).toNat+8 ≤ MEMORY_BYTES)
    (ha0_0:safeAccessValid (s.getReg .x10) 8=true) (ha0_8:safeAccessValid (s.getReg .x10+8#64) 8=true)
    (ha1_0:safeAccessValid (s.getReg .x11) 8=true) (ha1_8:safeAccessValid (s.getReg .x11+8#64) 8=true)
    (hrow48:safeAccessValid (s.getReg .x9+48#64) 8=true)
    (hne0:s.getReg .x10 ≠ s.getReg .x2+120#64) (hne0':s.getReg .x10+8#64 ≠ s.getReg .x2+120#64)
    (hne1:s.getReg .x11 ≠ s.getReg .x2+120#64) (hne1':s.getReg .x11+8#64 ≠ s.getReg .x2+120#64)
    (hne9:s.getReg .x9+48#64 ≠ s.getReg .x2+120#64)
    (hl0:s.getMem (s.getReg .x10)=nodeLo0 l) (hl1:s.getMem (s.getReg .x10+8#64)=nodeLo1 l)
    (hr0:s.getMem (s.getReg .x11)=nodeLo0 r) (hr1:s.getMem (s.getReg .x11+8#64)=nodeLo1 r)
    (hhdr:(s.getReg .x8 <<< 16)+s.getMem (s.getReg .x9+48#64)=packHdr0 0 kind layer idx1 idx2 step 0) :
    let q:=wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l,r]
    SafeSimRun s54KgImage s (hQuery q) 33 (fun t ans c =>
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
     t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
     t.getReg .x12=0#64 /\
     t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16] s t /\
     MemEqOutside [((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8),
      (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
     c=⟨33,35+ORACLE_QUERY_RISCV_CYCLES,1,1⟩):=by
 have h1:=symRun_safe_sound (ht:=tHjPre s 0 hsp_hi) s54HjPre
  (by have h:=CodeAt.sub codeAt_ms_hjoin 0 8 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54HjPre.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact ⟨hne9,hrow48,hne1',ha1_8,hne1,ha1_0,hne0',ha0_8,hne0,ha0_0,hsp⟩)
 set u1:=s54HjPre.res.toState s with hu1
 have r1:RegsPreserved [.x5,.x10,.x12,.x13,.x15,.x16] s u1:=SymState.regsPreserved rfl s _
 have mu1:∀ a,u1.getMem a=if a=s.getReg .x2+120#64 then s.getReg .x1 else s.getMem a:=by
  intro a;simp only [hu1,Result.toState,SGM,s54HjPre.res,memEval,Addr.eval,E.eval];rfl
 obtain ⟨u2,st_c,pu2,ra2,_,rc,mc⟩ :=
  s54_call_safe (tgt:=S54_PC_hash_merge_m) (CodeAt.sub codeAt_ms_hjoin 8 1 (by decide +kernel)) rfl (by dc) u1 rfl
 have hz_ne:∀ a:Word,a.toNat < 0x1060 -> a ≠ s.getReg .x2+120#64:=by
  intro a ha he;rw [he] at ha;om
 have hM:=s54_hash_merge_m_safe u2 pu2 kind layer idx1 idx2 step l r
  ((rc .x3 (by dc)).trans ((r1 .x3 (by dc)).trans hgp))
  ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by dc))];exact hz8)))
  ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by dc))];exact hz48)))
  ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by dc))];exact hz56)))
  hlhi hrhi
  ((rc .x10 (by dc)).trans hhdr)
  ((rc .x12 (by dc)).trans hl0) ((rc .x13 (by dc)).trans hl1)
  ((rc .x15 (by dc)).trans hr0) ((rc .x16 (by dc)).trans hr1)
 refine SafeSimRun.conseq (SafeSimRun.steps_then (h1.trans st_c)
  (SafeSimRun.then_steps_var (M:=13)
   (Q:=fun t ans c =>
    t.pc=s.getReg .x1 &&& ~~~1#64 /\
    t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
    t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
    t.getReg .x12=0#64 /\
    t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
    RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16] s t /\
    MemEqOutside [((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8),
     (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
    c=⟨24,26+ORACLE_QUERY_RISCV_CYCLES,1,1⟩)
   hM ?_)) (by have:s54HjPre.res.steps ≤ 8:=(by dc);om) ?_
 · rintro w ans c1 ⟨pw,_,_,_,w12,wh,_,_,wz8,wz48,wz56,rw1,mw1,hc1⟩ _
   subst hc1
   have pw':w.pc=S54_PC_ms_hjoin+36#64:=by rw [pw,ra2];dc
   have hld:=symRun_safe_sound s54HjPost (CodeAt.sub codeAt_ms_hjoin 9 1 (by decide +kernel)) w pw' (by
    simp only [Result.obligsSafe,s54HjPost.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     rw1 .x2 (by dc),rc .x2 (by dc),r1 .x2 (by dc)]
    exact hsp)
   set w1:=s54HjPost.res.toState w with hw1
   have rld:RegsPreserved [.x1] w w1:=SymState.regsPreserved rfl w _
   have mld:∀ a,w1.getMem a=w.getMem a:=SymState.memEq_of_nil rfl w _
   have w1_ra:w1.getReg .x1=s.getReg .x1:=by
    simp only [hw1,Result.toState,SGR,s54HjPost.res,RegFile.get,E.eval,
     BinOp.eval,rw1 .x2 (by dc),rc .x2 (by dc),r1 .x2 (by dc)]
    rw [mw1 _ (by
     have h1:=(s.getReg .x2+120#64);have ha:=hsp_hi;have hb:=hsp_lo
     intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
     rcases hr with rfl | rfl | rfl <;> (dsimp only;om)),mc,mu1,if_pos rfl]
   obtain ⟨w2,st_j,pw2,rj,mj⟩ :=
    s54_jmp_safe (tgt:=S54_PC_hout_nodem) (CodeAt.sub codeAt_ms_hjoin 10 1 (by decide +kernel)) rfl (by dc) w1 rfl
   obtain ⟨t,st_nm,pt,t10,t11,t12,rnm,mnm⟩ :=
    s54_hout_nodem_safe w2 pw2 ans ((rj .x12).trans ((rld .x12 (by dc)).trans w12))
     ((mj _).trans ((mld _).trans (wh 0 (by dc))))
     ((mj _).trans ((mld _).trans (wh 1 (by dc))))
     ((mj _).trans ((mld _).trans (wh 2 (by dc))))
   refine ⟨13,16,t,le_rfl,((hld.trans st_j).trans st_nm).of_eq rfl rfl,
    pt.trans (congrArg (· &&& ~~~1#64) ((rj .x1).trans w1_ra)),
    t10,t11,t12,
    (mnm _).trans ((mj _).trans ((mld _).trans wz8)),
    (mnm _).trans ((mj _).trans ((mld _).trans wz48)),
    (mnm _).trans ((mj _).trans ((mld _).trans wz56)),?_,?_,?_⟩
   · intro r hr
     by_cases h1r:r=.x1
     · subst h1r;exact (rnm .x1 (by dc)).trans ((rj .x1).trans w1_ra)
     · have hrc:r ∉ [Reg.x1]:=by simp [h1r]
       exact (rnm.mono (by dc) r hr).trans ((rj r).trans ((rld r hrc).trans
        ((rw1.mono (by dc) r hr).trans ((rc r hrc).trans (r1.mono (by dc) r hr)))))
   · intro a ha
     have hsp0:=ha ((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8) (by simp)
     have ha1:=ha (0x1000,0x1008) (by simp)
     have ha2:=ha (0x1010,0x1030) (by simp)
     have ha3:=ha (0x1040,0x1060) (by simp)
     dsimp only at hsp0 ha1 ha2 ha3
     rw [mnm,mj,mld,mw1 a (by
      intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> assumption),mc,mu1,if_neg]
     rintro rfl;om
   · simp only [ExecCost.add];congr 1
 · rintro t ans c ⟨c2,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,_,rfl⟩ _
   refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,?_⟩
   simp [ExecCost.add,s54HjPre.res,h10]
   om
shrincs_block s54AppSym:=rawRun { noAlias:=true } (CODE_ms_append.take 11) S54_PC_ms_append 16
theorem s54_ms_append_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_append)
    (eb sa n:Nat) (h18:s.getReg .x18=24#64)
    (heb:s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9)=W64 eb)
    (hsa:s.getReg .x24=W64 sa) (hn:s.getReg .x25=W64 n)
    (heb8:eb % 8=0) (heb_hi:eb+24*(n+1) ≤ VM_LO)
    (hsa8:sa % 8=0) (hsa_hi:sa+8 ≤ VM_LO)
    (hsep:sa+8 ≤ eb \/ eb+24*(n+1) ≤ sa)
    (hok0:safeAccessValid (s.getReg .x9) 8=true) (hok8:safeAccessValid (s.getReg .x9+8#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 12 18 t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x13=W64 eb /\
     t.getReg .x25=W64 (n+1) /\
     t.getMem (W64 (eb+24*n))=s.getReg .x10 /\
     t.getMem (W64 (eb+24*n+8))=s.getReg .x11 /\
     t.getMem (W64 (eb+24*n+16))=s.getReg .x12 /\
     t.getMem (W64 sa)=W64 (n+1) /\
     RegsPreserved [.x5,.x6,.x13,.x25] s t /\
     MemEqOutside [(eb+24*n,eb+24*(n+1)),(sa,sa+8)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hdst:(s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9)) +
     s.getReg .x25*s.getReg .x18=W64 (eb+24*n):=by
  rw [heb,hn,h18]
  apply BVE
  rw [BVA,BitVec.toNat_mul,BVN (by om),
   BVN (by om),BVN (by om)]
  simp only [BVO];om
 have h1:=symRun_safe_sound s54AppSym
  (by have h:=CodeAt.sub codeAt_ms_append 0 11 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54AppSym.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
    BinOp.eval,BVZ,hdst,hsa]
   refine ⟨ok_lo hsa8 hsa_hi,?_,?_,?_,hok0,hok8⟩
   · rw [← BitVec.ofNat_add];exact ok_lo (by om) (by om)
   · rw [← BitVec.ofNat_add];exact ok_lo (by om) (by om)
   · exact ok_lo (by om) (by om))
 set u:=s54AppSym.res.toState s with hu
 have hret:=SafeSteps.of_ret codeAt_ms_append 11 rfl u rfl
 have r1:RegsPreserved [.x5,.x6,.x13,.x25] s u:=SymState.regsPreserved rfl s _
 have hne_s:∀ k,k < 3 -> W64 (eb+24*n+8*k) ≠ W64 sa:=by
  intro k hk he
  have:=congrArg BitVec.toNat he
  rw [BVN (by om),BVN (by om)] at this;om
 have hne_e:∀ j k,j < 3 -> k < 3 -> j ≠ k ->
     W64 (eb+24*n+8*j) ≠ W64 (eb+24*n+8*k):=by
  intro j k hj hk hjk he
  have:=congrArg BitVec.toNat he
  rw [BVN (by om),BVN (by om)] at this;om
 refine ⟨_,(h1.trans hret).of_eq rfl rfl,
  by change u.getReg .x1 &&& ~~~1#64=_;rw [r1 .x1 (by dc)],
  by simpa [MGR,hu,Result.toState,SGR,s54AppSym.res,RegFile.get,E.eval,BinOp.eval] using heb,
  by simp only [MGR,hu,Result.toState,SGR,s54AppSym.res,RegFile.get,E.eval,BinOp.eval,hn];exact (BitVec.ofNat_add n 1).symm,
  ?_,?_,?_,?_,
  fun r hr => (MGR ..).trans (r1 r hr),?_⟩
 · simp only [MGM,hu,Result.toState,SGM,s54AppSym.res,
    memEval,Addr.eval,E.eval,BinOp.eval,hdst,hsa,BVZ]
   rw [if_neg (by simpa using hne_s 0 (by dc)),
    if_neg (by rw [show (16#64:Word)=W64 16 from rfl,← BitVec.ofNat_add];exact hne_e 0 2 (by dc) (by dc) (by dc)),
    if_neg (by rw [show (8#64:Word)=W64 8 from rfl,← BitVec.ofNat_add];exact hne_e 0 1 (by dc) (by dc) (by dc)),if_pos trivial]
 · simp only [MGM,hu,Result.toState,SGM,s54AppSym.res,
    memEval,Addr.eval,E.eval,BinOp.eval,hdst,hsa,BVZ]
   rw [if_neg (hne_s 1 (by dc)),if_neg (by rw [show (16#64:Word)=W64 16 from rfl,← BitVec.ofNat_add];exact hne_e 1 2 (by dc) (by dc) (by dc)),
    if_pos (by rw [show (8#64:Word)=W64 8 from rfl,← BitVec.ofNat_add])]
 · simp only [MGM,hu,Result.toState,SGM,s54AppSym.res,
    memEval,Addr.eval,E.eval,BinOp.eval,hdst,hsa,BVZ]
   rw [if_neg (hne_s 2 (by dc)),if_pos (by rw [show (16#64:Word)=W64 16 from rfl,← BitVec.ofNat_add])]
 · simp only [MGM,hu,Result.toState,SGM,s54AppSym.res,
    memEval,Addr.eval,E.eval,BinOp.eval,hdst,hsa,hn,BVZ,if_pos rfl]
   exact (BitVec.ofNat_add n 1).symm
 · intro a ha
   have ha1:=ha (eb+24*n,eb+24*(n+1)) (by simp)
   have ha2:=ha (sa,sa+8) (by simp)
   dsimp only at ha1 ha2
   rw [MGM,hu,Result.toState,SGM,memEval_eq_of_ne]
   intro kv hkv
   simp only [s54AppSym.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
   rcases hkv with rfl | rfl | rfl | rfl <;>
    simp only [Addr.eval,E.eval,BinOp.eval,hdst,hsa,BVZ]
   · rintro rfl;rw [BVN (by om)] at ha2;om
   · rintro rfl;rw [← BitVec.ofNat_add,BVN (by om)] at ha1;om
   · rintro rfl;rw [← BitVec.ofNat_add,BVN (by om)] at ha1;om
   · rintro rfl;rw [BVN (by om)] at ha1;om
shrincs_block s54Lk0:=rawRun {} (CODE_ms_link.take 2) S54_PC_ms_link 4
shrincs_block s54Lk1:=rawRun { noAlias:=true } ((CODE_ms_link.drop 3).take 9) (S54_PC_ms_link+12#64) 14
shrincs_block s54Lk2:=rawRun {} ((CODE_ms_link.drop 12).take 1) (S54_PC_ms_link+48#64) 4
shrincs_block s54Lk3:=rawRun {} ((CODE_ms_link.drop 14).take 7) (S54_PC_ms_link+56#64) 12
private theorem alignToDword_add4 {a:Nat} (ha:a % 8=0) (hlt:a+8 < 2 ^ 64) :
    alignToDword (W64 a+4#64)=W64 a:=by
 apply BVE
 rw [alignToDword_toNat,BVA,BVN (by om),
  show (4#64:Word).toNat=4 from rfl,NML (by om)]
 om
private theorem byteOffset_add4_div4 {a:Nat} (ha:a % 8=0) (hlt:a+8 < 2 ^ 64) :
    byteOffset (W64 a+4#64) / 4=1:=by
 unfold byteOffset
 rw [BitVec.toNat_and,BVA,BVN (by om),
  show (4#64:Word).toNat=4 from rfl,NML (by om),
  show (7#64:Word).toNat=7 from rfl,Nat.and_two_pow_sub_one_eq_mod _ 3]
 om
theorem s54_ms_link_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_link)
    (i j f eb bktBase m k sh:Nat) (v:Node)
    (hi:i < 2 ^ 64) (hj:j+1 < 2 ^ 16) (hf:f=32 \/ f=48)
    (hm1:1 ≤ m) (hm20:m ≤ 2 ^ 20) (hk_lt:k < m) (hsh:sh < 64)
    (hs0:s.getReg .x8=W64 i) (hs2:s.getReg .x18=24#64)
    (ha0:s.getReg .x10=W64 j) (ha3:s.getReg .x13=W64 eb)
    (ha4:s.getReg .x14=W64 f)
    (ht6:s.getReg .x31=0#64 \/ s.getReg .x31=W64 (m+k*2 ^ 32))
    (hz:s.getReg .x31=0#64 -> m=1) (hnz:s.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % m)
    (hsh_val:s.getMem (s.getReg .x9+40#64)=W64 sh)
    (hsh_ok:safeAccessValid (s.getReg .x9+40#64) 8=true)
    (hbkt:(W64 i <<< sh)+s.getReg .x15=W64 bktBase)
    (heb8:eb % 8=0) (heb_hi:eb+24*(j+1) ≤ VM_LO)
    (hb8:bktBase % 8=0) (hb_hi:bktBase+8*m ≤ VM_LO)
    (hv0:s.getMem (W64 (eb+24*j))=nodeLo0 v)
    (hv1:s.getMem (W64 (eb+24*j+8))=nodeLo1 v) (hvhi:nodeHiBit v=0)
    (hcur:let x:=v.toNat % m
     ∃ hd tl,hd < 2 ^ 16 /\ tl < 2 ^ 16 /\
      s.getMem (W64 (bktBase+8*x))=W64 (hd+tl*2 ^ 32) /\
      (0 < tl -> eb+24*tl ≤ VM_LO /\ (eb+24*tl ≤ bktBase \/ bktBase+8*m ≤ eb))) :
    let x:=v.toNat % m
    let bA:=bktBase+8*x
    let tl:=(s.getMem (W64 bA)).toNat / 2 ^ 32
    ∃ t kst cyc,kst ≤ 35 /\ cyc ≤ 64 /\ SafeSteps s54KgImage s kst cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x30=W64 (8*x) /\
     t.getMem (W64 bA) =
      (if tl=0 then W64 ((j+1)+(j+1)*2 ^ 32)
       else W64 ((s.getMem (W64 bA)).toNat % 2 ^ 32+(j+1)*2 ^ 32)) /\
     (0 < tl -> t.getMem (W64 (eb+24*(tl - 1)+16)) =
      s.getMem (W64 (eb+24*(tl - 1)+16)) ||| (W64 (j+1) <<< f)) /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29,.x30] s t /\
     MemEqOutside ((bA,bA+8) :: if 0 < tl then [(eb+24*(tl - 1)+16,eb+24*(tl - 1)+24)] else []) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have h0:=symRun_safe_sound s54Lk0
  (by have h:=CodeAt.sub codeAt_ms_link 0 2 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 set u0:=s54Lk0.res.toState s with hu0
 have r0:RegsPreserved [.x5] s u0:=SymState.regsPreserved rfl s _
 have m0:∀ a,u0.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 have u0_t0:u0.getReg .x5=W64 (eb+24*j):=by
  simp only [hu0,Result.toState,SGR,s54Lk0.res,RegFile.get,E.eval,BinOp.eval,
   ha3,ha0,hs2]
  apply BVE
  rw [BVA,BitVec.toNat_mul,BVN (by om),
   BVN (by om),BVN (by om)]
  simp only [BVO];om
 obtain ⟨u1,st_c,pu1,rt2,rt2_a,rc,mc⟩ :=
  s54_call_t2_safe (tgt:=S54_PC_ms_res) (CodeAt.sub codeAt_ms_link 2 1 (by decide +kernel)) rfl (by dc) u0 rfl
 obtain ⟨u2,krs,crs,hkrs,hcrs,st_rs,pu2,u2_t5,rrs,mrs⟩ :=
  s54_ms_res_safe u1 pu1 (eb+24*j) m k v hm1 hm20 hk_lt (by om) (by om)
   ((rc .x5 (by dc)).trans u0_t0)
   (by rw [rc .x31 (by dc),r0 .x31 (by dc)];exact ht6)
   (fun h => hz (by rwa [rc .x31 (by dc),r0 .x31 (by dc)] at h))
   (fun h => hnz (by rwa [rc .x31 (by dc),r0 .x31 (by dc)] at h))
   (by rw [mc,m0];exact hv0) (by rw [mc,m0];exact hv1) hvhi
 have pu2':u2.pc=S54_PC_ms_link+12#64:=by rw [pu2,rt2_a];dc
 have r02:RegsPreserved [.x5,.x6,.x7,.x28,.x29,.x30] s u2 :=
  (r0.trans rc (c:=[.x5,.x7]) (by dc) (by dc)).trans rrs (by dc) (by dc)
 have m02:∀ a,u2.getMem a=s.getMem a:=fun a => (mrs a).trans ((mc a).trans (m0 a))
 set x:=v.toNat % m with hx_def
 have hx_lt:x < m:=Nat.mod_lt _ hm1
 have hbA_eq:(u2.getReg .x8 <<< ((u2.getMem (u2.getReg .x9+40#64)).toNat % 64)) +
     u2.getReg .x15+u2.getReg .x30=W64 (bktBase+8*x):=by
  rw [r02 .x8 (by dc),hs0,r02 .x9 (by dc),m02,hsh_val,BVN (by om),
   NML hsh,r02 .x15 (by dc),hbkt,u2_t5,← BitVec.ofNat_add]
 obtain ⟨hd,tl,hhd,htl,hmemB,htl_hi⟩:=hcur
 have hmemB':s.getMem (W64 (bktBase+8*x))=W64 (hd+tl*2 ^ 32):=hmemB
 have htl_eq:(s.getMem (W64 (bktBase+8*x))).toNat / 2 ^ 32=tl:=by
  rw [hmemB',BVN (by om)];om
 have hhd_eq:(s.getMem (W64 (bktBase+8*x))).toNat % 2 ^ 32=hd:=by
  rw [hmemB',BVN (by om)];om
 have h1:=symRun_safe_sound (ht:=tLk1 u2 _ hbA_eq (by om)) s54Lk1 (CodeAt.sub codeAt_ms_link 3 9 (by decide +kernel)) u2 pu2' (by
  simp only [Result.obligsSafe,s54Lk1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
   hbA_eq,show signExtend12 40#12=40#64 from rfl]
  have h4:W64 (bktBase+8*x)+4#64=W64 (bktBase+8*x+4) :=
   (BitVec.ofNat_add ..).symm
  repeat (first
   | (rw [r02 .x9 (by dc)];exact hsh_ok)
   | (rw [h4];exact ok_sub_lo (by om) (by om))
   | (rw [BVN (by om)];om)
   | refine ⟨?_,?_⟩))
 set u3:=s54Lk1.res.toState u2 with hu3
 have r1:RegsPreserved [.x5,.x6,.x10,.x28] u2 u3:=SymState.regsPreserved rfl u2 _
 have hal4:alignToDword (W64 (bktBase+8*x)+4#64)=W64 (bktBase+8*x) :=
  alignToDword_add4 (by om) (by om)
 have hbo4:byteOffset (W64 (bktBase+8*x)+4#64) / 4=1 :=
  byteOffset_add4_div4 (by om) (by om)
 have u3_t3:u3.getReg .x28=W64 tl:=by
  simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,BinOp.eval,
   UnOp.eval,LoadKind.fromWord,BVZ,show signExtend12 40#12=40#64 from rfl,hbA_eq,
   hal4,hbo4]
  rw [m02,hmemB']
  exact extractWord32_1_ofNat (a:=hd) (b:=tl) (by om) (by om)
 have u3_mem:∀ a,u3.getMem a =
     if a=W64 (bktBase+8*x) then W64 (hd+(j+1)*2 ^ 32)
     else s.getMem a:=by
  intro a
  simp only [hu3,Result.toState,SGM,s54Lk1.res,memEval,Addr.eval,E.eval,
   BinOp.eval,BVZ,StoreKind.merge,show signExtend12 40#12=40#64 from rfl,hbA_eq,
   hal4,hbo4,r02 .x10 (by dc),ha0]
  rw [m02]
  split_ifs with ha
  · rw [hmemB',← BitVec.ofNat_add];exact replaceWord32_1_ofNat (by om) (by om) (by om)
  · exact m02 a
 have hl0s:s54Lk0.res.steps ≤ 2:=by dc
 have hl0c:s54Lk0.res.cycles ≤ 6:=by dc
 have hl1s:s54Lk1.res.steps ≤ 9:=by dc
 have hl1c:s54Lk1.res.cycles ≤ 12:=by dc
 by_cases htl0:tl=0
 · have pu3:u3.pc=S54_PC_ms_link+48#64:=by
    simp only [hu3,Result.toState,SPC,s54Lk1.res,E.eval,BinOp.eval,CmpOp.eval,
     UnOp.eval,LoadKind.fromWord,BVZ,show signExtend12 40#12=40#64 from rfl,hbA_eq,
     hal4,hbo4]
    rw [m02,hmemB',extractWord32_1_ofNat (a:=hd) (b:=tl) (by om) (by om),htl0]
    rfl
   have h2:=symRun_safe_sound (ht:=tLk2 u3 (bktBase+8*x) (by simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,BinOp.eval,show signExtend12 40#12=40#64 from rfl,hbA_eq]) (by om)) s54Lk2 (CodeAt.sub codeAt_ms_link 12 1 (by decide +kernel)) u3 pu3 (by
    simp only [Result.obligsSafe,s54Lk2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     BinOp.eval,BVZ]
    have u3_t1:u3.getReg .x6=W64 (bktBase+8*x):=by
     simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,
      BinOp.eval,show signExtend12 40#12=40#64 from rfl,hbA_eq]
    rw [u3_t1]
    exact ⟨by rw [BVN (by om)];om,ok_sub_lo (by om) (by om)⟩)
   set u4:=s54Lk2.res.toState u3 with hu4
   have hret:=SafeSteps.of_ret codeAt_ms_link 13 rfl u4 rfl
   have r2:RegsPreserved [] u3 u4:=SymState.regsPreserved rfl u3 _
   have hl2s:s54Lk2.res.steps ≤ 1:=by dc
   have hl2c:s54Lk2.res.cycles ≤ 1:=by dc
   refine ⟨_,s54Lk0.res.steps+1+krs+s54Lk1.res.steps+s54Lk2.res.steps+1,
    s54Lk0.res.cycles+1+crs+s54Lk1.res.cycles+s54Lk2.res.cycles+1,by om,by om,
    ((((h0.trans st_c).trans st_rs).trans h1).trans h2).trans hret,
    ?_,?_,?_,fun h => absurd h (by om),?_,?_⟩
   · change u4.getReg .x1 &&& ~~~1#64=_
     rw [r2 .x1 (by dc),r1 .x1 (by dc),r02 .x1 (by dc)]
   · rw [MGR,r2 .x30 (by dc),r1 .x30 (by dc),u2_t5]
   · rw [htl_eq,if_pos htl0]
     simp only [MGM,hu4,Result.toState,SGM,s54Lk2.res,
      memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,BVZ]
     have u3_t1:u3.getReg .x6=W64 (bktBase+8*x):=by
      simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,
       BinOp.eval,show signExtend12 40#12=40#64 from rfl,hbA_eq]
     have u3_a0:u3.getReg .x10=W64 (j+1):=by
      simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,
       BinOp.eval,r02 .x10 (by dc),ha0];exact (BitVec.ofNat_add j 1).symm
     rw [u3_t1,u3_a0,if_pos rfl,u3_mem,if_pos rfl]
     exact replaceWord32_0_ofNat (by om) (by om) (by om)
   · intro r hr;rw [MGR]
     exact (r2.mono (by dc) r hr).trans ((r1.mono (by dc) r hr).trans (r02.mono (by dc) r hr))
   · intro a ha
     have haB:=ha (bktBase+8*x,bktBase+8*x+8) (by simp)
     dsimp only at haB
     have hneB:a ≠ W64 (bktBase+8*x):=by
      rintro rfl;rw [BVN (by om)] at haB;om
     have u3_t1:u3.getReg .x6=W64 (bktBase+8*x):=by
      simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,
       BinOp.eval,show signExtend12 40#12=40#64 from rfl,hbA_eq]
     simp only [MGM,hu4,Result.toState,SGM,s54Lk2.res,
      memEval,Addr.eval,E.eval,u3_t1,BVZ,if_neg hneB,u3_mem]
 · have htl_pos:0 < tl:=by om
   have hne0:W64 tl ≠ 0#64:=fun he => by
    have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;simp at this;om
   have pu3:u3.pc=S54_PC_ms_link+56#64:=by
    simp only [hu3,Result.toState,SPC,s54Lk1.res,E.eval,BinOp.eval,CmpOp.eval,
     UnOp.eval,LoadKind.fromWord,BVZ,show signExtend12 40#12=40#64 from rfl,hbA_eq,
     hal4,hbo4]
    rw [m02,hmemB',extractWord32_1_ofNat (a:=hd) (b:=tl) (by om) (by om)]
    simp only [bne_iff_ne,ne_eq,hne0,not_false_eq_true,ite_true]
    rfl
   have he_tl:u3.getReg .x13+(u3.getReg .x28+18446744073709551615#64)*u3.getReg .x18 =
       W64 (eb+24*(tl - 1)):=by
    rw [r1 .x13 (by dc),r02 .x13 (by dc),ha3,r1 .x18 (by dc),r02 .x18 (by dc),
     hs2,u3_t3]
    apply BVE
    rw [BVA,BitVec.toNat_mul,BVA,BVN (by om),
     BVN (by om),BVN (by om)]
    simp only [BVO];om
   have ⟨htl_hi',htl_sep⟩:=htl_hi htl_pos
   have hne_eb_bA:W64 (eb+24*(tl - 1)+16) ≠ W64 (bktBase+8*x):=by
    intro heq
    have htn:=congrArg BitVec.toNat heq
    rw [BVN (by om),BVN (by om)] at htn
    om
   have h3:=symRun_safe_sound (ht:=tLk3 u3 _ he_tl (by om)) s54Lk3 (CodeAt.sub codeAt_ms_link 14 7 (by decide +kernel)) u3 pu3 (by
    simp only [Result.obligsSafe,s54Lk3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     BinOp.eval,he_tl,show signExtend12 16#12=16#64 from rfl]
    rw [← BitVec.ofNat_add]
    repeat (first | exact ok_lo (by om) (by om) | refine ⟨?_,?_⟩))
   set u4:=s54Lk3.res.toState u3 with hu4
   have hret:=SafeSteps.of_ret codeAt_ms_link 21 rfl u4 rfl
   have r3:RegsPreserved [.x5,.x10,.x28] u3 u4:=SymState.regsPreserved rfl u3 _
   have u3_a0:u3.getReg .x10=W64 (j+1):=by
    simp only [hu3,Result.toState,SGR,s54Lk1.res,RegFile.get,E.eval,
     BinOp.eval,r02 .x10 (by dc),ha0];exact (BitVec.ofNat_add j 1).symm
   have hl3s:s54Lk3.res.steps ≤ 7:=by dc
   have hl3c:s54Lk3.res.cycles ≤ 10:=by dc
   refine ⟨_,s54Lk0.res.steps+1+krs+s54Lk1.res.steps+s54Lk3.res.steps+1,
    s54Lk0.res.cycles+1+crs+s54Lk1.res.cycles+s54Lk3.res.cycles+1,by om,by om,
    ((((h0.trans st_c).trans st_rs).trans h1).trans h3).trans hret,
    ?_,?_,?_,?_,?_,?_⟩
   · change u4.getReg .x1 &&& ~~~1#64=_
     rw [r3 .x1 (by dc),r1 .x1 (by dc),r02 .x1 (by dc)]
   · rw [MGR,r3 .x30 (by dc),r1 .x30 (by dc),u2_t5]
   · rw [htl_eq,hhd_eq,if_neg htl0]
     simp only [MGM,hu4,Result.toState,SGM,s54Lk3.res,
      memEval,Addr.eval,E.eval,BinOp.eval,he_tl,show signExtend12 16#12=16#64 from rfl,
      ← BitVec.ofNat_add]
     rw [if_neg hne_eb_bA.symm,u3_mem,if_pos rfl]
   · intro _
     rw [htl_eq]
     simp only [MGM,hu4,Result.toState,SGM,s54Lk3.res,
      memEval,Addr.eval,E.eval,BinOp.eval,he_tl,show signExtend12 16#12=16#64 from rfl,
      ← BitVec.ofNat_add,if_pos rfl,u3_a0,r1 .x14 (by dc),r02 .x14 (by dc),ha4]
     rw [BVN (by om),NML (by om),u3_mem,if_neg hne_eb_bA,if_pos trivial]
   · intro r hr;rw [MGR]
     exact (r3.mono (by dc) r hr).trans ((r1.mono (by dc) r hr).trans (r02.mono (by dc) r hr))
   · intro a ha
     have haB:=ha (bktBase+8*x,bktBase+8*x+8) (by simp)
     have haE:=ha (eb+24*(tl - 1)+16,eb+24*(tl - 1)+24) (by rw [htl_eq,if_pos htl_pos];simp)
     dsimp only at haB haE
     simp only [MGM,hu4,Result.toState,SGM,s54Lk3.res,
      memEval,Addr.eval,E.eval,BinOp.eval,he_tl,show signExtend12 16#12=16#64 from rfl,
      ← BitVec.ofNat_add]
     rw [if_neg (by rintro rfl;rw [BVN (by om)] at haE;om),u3_mem,
      if_neg (by rintro rfl;rw [BVN (by om)] at haB;om)]
shrincs_block s54MkPre0:=rawRun {} (CODE_ms_mark.take 1) S54_PC_ms_mark 4
shrincs_block s54MkPre1:=rawRun {} ((CODE_ms_mark.drop 2).take 7) (S54_PC_ms_mark+8#64) 12
shrincs_block s54MkChk:=rawRun {} ((CODE_ms_mark.drop 9).take 1) (S54_PC_ms_mark+36#64) 4
shrincs_block s54MkBody:=rawRun { noAlias:=true } ((CODE_ms_mark.drop 10).take 13) (S54_PC_ms_mark+40#64) 20
def MarkChain (s:MachineState) (eb:Nat):List Nat -> Prop
 | [] => True
 | e :: rest =>
     s.getMem (W64 (0x172000+8*e))=W64 (hd1 rest) /\
     MarkChain s eb rest
private theorem s54_ms_mark_loop_safe (eb m:Nat) (flag:Word)
    (heb8:eb % 8=0) (heb_lo:0x190000 ≤ eb) (heb_hi:eb+24*m ≤ VM_LO) (hm:m < 2 ^ 16) :
    ∀ (l:List Nat) (s:MachineState),
     s.pc=S54_PC_ms_mark+36#64 ->
     s.getReg .x5=W64 (hd1 l) ->
     s.getReg .x13=W64 eb ->
     s.getReg .x14=flag ->
     s.getReg .x18=24#64 ->
     s.getReg .x31=0x124000#64 ->
     (∀ e ∈ l,e < m) ->
     l.Nodup ->
     (∀ e ∈ l,(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144) ->
     MarkChain s eb l ->
     ∃ t k cyc,k ≤ 14*l.length+2 /\ cyc ≤ 17*l.length+2 /\
      SafeSteps s54KgImage s k cyc t /\
      t.pc=s.getReg .x1 &&& ~~~1#64 /\
      RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t /\
      (∀ a:Word,
       (∀ e ∈ l,a ≠ W64 (0x124000+8*((s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16))) ->
       t.getMem a=s.getMem a) /\
      (∀ e ∈ l,
       let ri:=(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16
       (∀ e' ∈ l,e' ≠ e -> (s.getMem (W64 (eb+24*e'+16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ ri) ->
       t.getMem (W64 (0x124000+8*ri))=(W64 (e+1) &&& flag)):=by
 intro l
 induction l with
 | nil =>
  intro s hpc h5 _ _ _ _ _ _ _ _
  have h1:=symRun_safe_sound s54MkChk (CodeAt.sub codeAt_ms_mark 9 1 (by decide +kernel)) s hpc trivial
  set u:=s54MkChk.res.toState s with hu
  have pu:u.pc=S54_PC_ms_mark+W64 (4*23):=by
   simp only [hu,Result.toState,SPC,s54MkChk.res,E.eval,CmpOp.eval,h5];rfl
  have hret:=SafeSteps.of_ret codeAt_ms_mark 23 rfl u pu
  have ru1:RegsPreserved [] s u:=SymState.regsPreserved rfl s _
  refine ⟨_,2,2,by om,by om,(h1.trans hret).of_eq rfl rfl,
   by change u.getReg .x1 &&& ~~~1#64=_;rw [ru1 .x1 (by simp)],
   fun r _ => (MGR ..).trans (ru1 r (by simp)),
   fun a _ => (MGM ..).trans (SymState.memEq_of_nil rfl s _ a),
   fun _ h => nomatch h⟩
 | cons e rest ih =>
  intro s hpc h5 h13 h14 h18 h31 hlt hnd hri_all ⟨hnxt,hch⟩
  obtain ⟨he_notin,hnd_rest⟩:=List.nodup_cons.mp hnd
  have he:e < m:=hlt e (List.mem_cons_self ..)
  have hri_lt:(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144 :=
   hri_all e (List.mem_cons_self ..)
  have h1:=symRun_safe_sound s54MkChk (CodeAt.sub codeAt_ms_mark 9 1 (by decide +kernel)) s hpc trivial
  set u:=s54MkChk.res.toState s with hu
  have hne0:W64 (e+1) ≠ 0#64:=fun h => by
   have:=congrArg BitVec.toNat h;rw [BVN (by om)] at this;simp at this
  have pu:u.pc=S54_PC_ms_mark+40#64:=by
   simp only [hu,Result.toState,SPC,s54MkChk.res,E.eval,CmpOp.eval,h5,hd1,
    beq_iff_eq,hne0,ite_false]
   rfl
  have ru:∀ r,u.getReg r=s.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp)
  have mu:∀ a,u.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  have hV:VM_LO=0xf80000:=rfl
  have he_addr:u.getReg .x13+(u.getReg .x5+18446744073709551615#64)*u.getReg .x18 =
      W64 (eb+24*e):=by
   rw [ru,ru,ru,h13,h5,h18,hd1]
   apply BVE
   rw [BVA,BitVec.toNat_mul,BVA,BVN (by om),
    BVN (by om),BVN (by om)]
   simp only [BVO];om
  set ri:=(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16 with hri_def
  have hri_eq:((extractHalfword (u.getMem (W64 (eb+24*e)+16#64)) 1).zeroExtend 64) =
      W64 ri:=by
   apply BVE
   rw [extractHalfword_zeroExtend_toNat,show (16#64:Word)=W64 16 from rfl,
    ← BitVec.ofNat_add,mu,BVN (by om)]
  have hri_dst:u.getReg .x31+(W64 ri <<< 3)=W64 (0x124000+8*ri):=by
   rw [ru,h31,bv_shl_ofNat_64 (by dc) (by om),← BitVec.ofNat_add];congr 1;om
  have hhn_addr:0x172000#64+((u.getReg .x5+18446744073709551615#64) <<< 3) =
      W64 (0x172000+8*e):=by
   rw [ru,h5,hd1]
   have hsub:W64 (e+1)+18446744073709551615#64=W64 e:=by
    apply BVE
    rw [BVA,BVN (by om),BVN (by om)]
    simp only [BVO];om
   rw [hsub,bv_shl_ofNat_64 (by dc) (by om),← BitVec.ofNat_add];congr 1;om
  have hhn_addr':((u.getReg .x5+18446744073709551615#64) <<< 3)+0x172000#64 =
      W64 (0x172000+8*e):=by
   rw [BitVec.add_comm];exact hhn_addr
  have h2:=symRun_safe_sound s54MkBody (CodeAt.sub codeAt_ms_mark 10 13 (by decide +kernel)) u pu (by
   simp only [Result.obligsSafe,s54MkBody.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
    BinOp.eval,UnOp.eval,LoadKind.fromWord,show (3#64:Word).toNat % 64=3 from rfl,
    show (2 / 2:Nat)=1 from rfl,
    BVZ,show (16#64:Word)=W64 16 from rfl,
    he_addr,hri_eq,hri_dst,hhn_addr,hhn_addr']
   refine ⟨?_,ok_lo (by om) (by om),ok_lo (by om) (by om),?_,?_⟩
   · intro heq;have:=congrArg BitVec.toNat heq
     rw [BVN (by om),BVN (by om)] at this;om
   · rw [BVN (by om)];om
   · rw [← BitVec.ofNat_add];exact ok_sub_lo (by om) (by om))
  set v:=s54MkBody.res.toState u with hv
  have rv:RegsPreserved [.x5,.x6,.x7,.x28,.x29] u v:=SymState.regsPreserved rfl u _
  have mv:∀ a,v.getMem a =
      if a=W64 (0x124000+8*ri) then (W64 (e+1) &&& flag)
      else s.getMem a:=by
   intro a
   simp only [hv,Result.toState,SGM,s54MkBody.res,memEval,Addr.eval,E.eval,
    BinOp.eval,UnOp.eval,LoadKind.fromWord,show (3#64:Word).toNat % 64=3 from rfl,
    show (2 / 2:Nat)=1 from rfl,
    BVZ,show (16#64:Word)=W64 16 from rfl]
   rw [he_addr,hri_eq,hri_dst]
   simp only [ru,mu]
   rw [h5,hd1,h14]
  have hv_eb:∀ x < m,v.getMem (W64 (eb+24*x+16))=s.getMem (W64 (eb+24*x+16)):=by
   intro x hx;rw [mv,if_neg];intro heq
   have:=congrArg BitVec.toNat heq
   rw [BVN (by om),BVN (by om)] at this;om
  have hv5:v.getReg .x5=W64 (hd1 rest):=by
   simp only [hv,Result.toState,SGR,s54MkBody.res,RegFile.get,E.eval,
    BinOp.eval,show (3#64:Word).toNat % 64=3 from rfl,hhn_addr',mu];exact hnxt
  have hch_v:MarkChain v eb rest:=by
   have aux:∀ r,(∀ x ∈ r,x < m) -> MarkChain s eb r -> MarkChain v eb r:=by
    intro r;induction r with
    | nil => intros;trivial
    | cons y ys ihy =>
     intro hyl ⟨hy1,hy2⟩
     have hy:=hyl y (List.mem_cons_self ..)
     refine ⟨?_,ihy (fun z hz => hyl z (List.mem_cons_of_mem _ hz)) hy2⟩
     rw [mv,if_neg];exact hy1
     intro heq;have:=congrArg BitVec.toNat heq
     rw [BVN (by om),BVN (by om)] at this;om
   exact aux rest (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hch
  obtain ⟨t,k',c',hk',hc',st',pt,rt,mt,hm_t⟩ :=
   ih v rfl hv5 ((rv .x13 (by dc)).trans ((ru _).trans h13))
    ((rv .x14 (by dc)).trans ((ru _).trans h14))
    ((rv .x18 (by dc)).trans ((ru _).trans h18))
    ((rv .x31 (by dc)).trans ((ru _).trans h31))
    (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd_rest
    (fun x hx => by rw [hv_eb x (hlt x (List.mem_cons_of_mem _ hx))];exact hri_all x (List.mem_cons_of_mem _ hx))
    hch_v
  have hchk_s:s54MkChk.res.steps ≤ 1:=by dc
  have hchk_c:s54MkChk.res.cycles ≤ 1:=by dc
  have hbody_s:s54MkBody.res.steps ≤ 13:=by dc
  have hbody_c:s54MkBody.res.cycles ≤ 16:=by dc
  refine ⟨t,s54MkChk.res.steps+s54MkBody.res.steps+k',
   s54MkChk.res.cycles+s54MkBody.res.cycles+c',by simp only [List.length_cons] at *;om,
   by simp only [List.length_cons] at *;om,
   (h1.trans h2).trans st',
   pt.trans (congrArg (· &&& ~~~1#64) ((rv .x1 (by dc)).trans (ru .x1))),
   fun r hr => (rt r hr).trans ((rv r hr).trans (ru r)),?_,?_⟩
  · intro a ha
    rw [mt a (fun x hx => by
     rw [hv_eb x (hlt x (List.mem_cons_of_mem _ hx))]
     exact ha x (List.mem_cons_of_mem _ hx)),mv,if_neg (ha e (List.mem_cons_self ..))]
  · intro x hx
    dsimp only
    intro huniq
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [mt _ (fun y hy => by
       rw [hv_eb y (hlt y (List.mem_cons_of_mem _ hy))]
       intro heq
       have htn:=congrArg BitVec.toNat heq
       have hry:=hri_all y (List.mem_cons_of_mem _ hy)
       rw [BVN (by om),BVN (by om)] at htn
       have hye:y ≠ x:=fun h => he_notin (h ▸ hy)
       exact huniq y (List.mem_cons_of_mem _ hy) hye (by om)),mv,if_pos rfl]
    · have hmv_x:=hv_eb x (hlt x (List.mem_cons_of_mem _ hx'))
      simpa [hmv_x] using hm_t x hx' (fun y hy hne => by
       rw [hv_eb y (hlt y (List.mem_cons_of_mem _ hy)),hmv_x]
       exact huniq y (List.mem_cons_of_mem _ hy) hne)
theorem s54_ms_mark_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_mark)
    (eb m x11:Nat) (l:List Nat) (a4:Word)
    (heb8:eb % 8=0) (heb_lo:0x190000 ≤ eb) (heb_hi:eb+24*m ≤ VM_LO)
    (hm:m < 2 ^ 16) (hx11_lo:1 ≤ x11) (hx11_hi:x11 ≤ 6144)
    (hsp:safeAccessValid (s.getReg .x2+120#64) 8=true)
    (hsp_hi:VM_HI ≤ (s.getReg .x2+120#64).toNat)
    (hok0:safeAccessValid (s.getReg .x9) 8=true) (hok8:safeAccessValid (s.getReg .x9+8#64) 8=true)
    (hne0:s.getReg .x9 ≠ s.getReg .x2+120#64) (hne8:s.getReg .x9+8#64 ≠ s.getReg .x2+120#64)
    (heb:s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9)=W64 eb)
    (hs2:s.getReg .x18=24#64) (hs11:s.getReg .x27=W64 x11) (ha4:s.getReg .x14=a4)
    (hhead:s.getMem (W64 (0x118000+8*(x11 - 1)))=W64 (hd1 l))
    (hlt:∀ e ∈ l,e < m) (hnodup:l.Nodup)
    (hri_all:∀ e ∈ l,(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144)
    (hch:MarkChain s eb l) :
    ∃ t k cyc,k ≤ 14*l.length+16 /\ cyc ≤ 17*l.length+19 /\
     SafeSteps s54KgImage s k cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     RegsPreserved [.x5,.x6,.x7,.x13,.x14,.x28,.x29,.x31] s t /\
     MemEqOutside [((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8),
      (0x124000,0x130000)] s t /\
     (∀ e ∈ l,
      let ri:=(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16
      (∀ e' ∈ l,e' ≠ e -> (s.getMem (W64 (eb+24*e'+16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ ri) ->
      t.getMem (W64 (0x124000+8*ri))=(W64 (e+1) &&& (0#64 - a4))) /\
     (∀ y < 6144,
      (∀ e ∈ l,(s.getMem (W64 (eb+24*e+16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ y) ->
      t.getMem (W64 (0x124000+8*y))=s.getMem (W64 (0x124000+8*y))):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hH:VM_HI=0xfc0000:=rfl
 have h1:=symRun_safe_sound (ht:=tMkPre0 s 0 hsp_hi) s54MkPre0
  (by have h:=CodeAt.sub codeAt_ms_mark 0 1 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54MkPre0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval];exact hsp)
 set u1:=s54MkPre0.res.toState s with hu1
 have r1:∀ r,u1.getReg r=s.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp)
 have m1:∀ a,u1.getMem a=if a=s.getReg .x2+120#64 then s.getReg .x1 else s.getMem a:=by
  intro a;simp only [hu1,Result.toState,SGM,s54MkPre0.res,memEval,Addr.eval,E.eval];rfl
 obtain ⟨u2,st_c,pu2,ra2,ra2_a,rc,mc⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_base) (CodeAt.sub codeAt_ms_mark 1 1 (by decide +kernel)) rfl (by dc) u1 rfl
 obtain ⟨u3,st_b,pu3,u3_a3,rb,mb⟩ :=
  s54_ms_base_safe u2 pu2
   (by rw [rc .x9 (by dc),r1 .x9];exact hok0)
   (by rw [rc .x9 (by dc),r1 .x9];exact hok8)
 have pu3':u3.pc=S54_PC_ms_mark+8#64:=by rw [pu3,ra2_a];dc
 have u3_eb:u3.getReg .x13=W64 eb:=by
  rw [u3_a3,rc .x9 (by dc),rc .x8 (by dc),r1 .x9,r1 .x8,mc,mc,m1,m1,
   if_neg hne8,if_neg hne0];exact heb
 have hhd_addr':(u3.getReg .x27 <<< ((3#64:Word).toNat % 64))+0x117ff8#64 =
     W64 (0x118000+8*(x11 - 1)):=by
  rw [rb .x27 (by dc),rc .x27 (by dc),r1 .x27,hs11,show (3#64:Word).toNat % 64=3 from rfl,
   bv_shl_ofNat_64 (by dc) (by om)]
  apply BVE
  rw [BVA,BVN (by om),BVN (by om)]
  simp only [BVO];om
 have h2:=symRun_safe_sound s54MkPre1 (CodeAt.sub codeAt_ms_mark 2 7 (by decide +kernel)) u3 pu3' (by
  simp only [Result.obligsSafe,s54MkPre1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   BinOp.eval,rb .x2 (by dc),rc .x2 (by dc),r1 .x2,hhd_addr']
  exact ⟨ok_lo (by om) (by om),hsp⟩)
 set u4:=s54MkPre1.res.toState u3 with hu4
 have r2:RegsPreserved [.x1,.x5,.x6,.x14,.x31] u3 u4:=SymState.regsPreserved rfl u3 _
 have m2:∀ a,u4.getMem a=u1.getMem a:=fun a =>
  (SymState.memEq_of_nil rfl u3 _ a).trans ((mb a).trans (mc a))
 have hne_sp_lo:∀ a:Nat,a < VM_LO -> W64 a ≠ s.getReg .x2+120#64:=by
  intro a ha he;have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;om
 have u4_ra:u4.getReg .x1=s.getReg .x1:=by
  simp only [hu4,Result.toState,SGR,s54MkPre1.res,RegFile.get,E.eval,
   BinOp.eval,rb .x2 (by dc),rc .x2 (by dc),r1 .x2,mb,mc,m1,if_pos rfl]
  rfl
 have u4_5:u4.getReg .x5=W64 (hd1 l):=by
  simp only [hu4,Result.toState,SGR,s54MkPre1.res,RegFile.get,E.eval,
   BinOp.eval,hhd_addr',mb,mc]
  rw [m1,if_neg (hne_sp_lo (0x118000+8*(x11 - 1)) (by om))];exact hhead
 have u4_14:u4.getReg .x14=0#64 - a4:=by
  simp only [hu4,Result.toState,SGR,s54MkPre1.res,RegFile.get,E.eval,
   BinOp.eval,rb .x14 (by dc),rc .x14 (by dc),r1 .x14,ha4]
 have u4_eb:∀ x < m,u4.getMem (W64 (eb+24*x+16))=s.getMem (W64 (eb+24*x+16)):=by
  intro x hx;rw [m2,m1,if_neg (hne_sp_lo _ (by om))]
 have hch_u4:MarkChain u4 eb l:=by
  have aux:∀ r,(∀ x ∈ r,x < m) -> MarkChain s eb r -> MarkChain u4 eb r:=by
   intro r;induction r with
   | nil => intros;trivial
   | cons y ys ihy =>
    intro hyl ⟨hy1,hy2⟩
    have hy:=hyl y (List.mem_cons_self ..)
    exact ⟨by rw [m2,m1,if_neg (hne_sp_lo _ (by om))];exact hy1,
     ihy (fun z hz => hyl z (List.mem_cons_of_mem _ hz)) hy2⟩
  exact aux l hlt hch
 obtain ⟨t,kl,cl,hkl,hcl,st_l,pt,rl,ml,hmark⟩ :=
  s54_ms_mark_loop_safe eb m (0#64 - a4) heb8 heb_lo heb_hi hm l u4 rfl u4_5
   ((r2 .x13 (by dc)).trans u3_eb) u4_14
   ((r2 .x18 (by dc)).trans ((rb .x18 (by dc)).trans ((rc .x18 (by dc)).trans ((r1 .x18).trans hs2))))
   rfl hlt hnodup (fun e he => by rw [u4_eb e (hlt e he)];exact hri_all e he) hch_u4
 have hpre0_s:s54MkPre0.res.steps=1:=rfl
 have hpre0_c:s54MkPre0.res.cycles=1:=rfl
 have hpre1_s:s54MkPre1.res.steps=7:=rfl
 have hpre1_c:s54MkPre1.res.cycles=7:=rfl
 refine ⟨t,1+1+5+7+kl,1+1+8+7+cl,by om,by om,
  ((((h1.trans st_c).trans st_b).trans h2).trans st_l).of_eq rfl rfl,
  pt.trans (congrArg (· &&& ~~~1#64) u4_ra),?_,?_,?_,?_⟩
 · intro r hr
   by_cases h1r:r=.x1
   · subst h1r;exact (rl .x1 (by dc)).trans u4_ra
   · have rb':RegsPreserved [.x5,.x6,.x7,.x13,.x14,.x28,.x29,.x31] u2 u3 :=
      rb.mono (by dc)
     have hr2:r ∉ [Reg.x1,.x5,.x6,.x14,.x31]:=by
      intro h;rcases List.mem_cons.mp h with rfl | h
      · exact h1r rfl
      · exact hr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;rcases h with rfl | rfl | rfl | rfl <;> dc)
     have hrc:r ∉ [Reg.x1]:=by simp [h1r]
     exact (rl.mono (by dc) r hr).trans ((r2 r hr2).trans ((rb' r hr).trans ((rc r hrc).trans (r1 r))))
 · intro a ha
   have ha_sp:=ha ((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8) (by simp)
   have ha_mk:=ha (0x124000,0x130000) (by simp)
   dsimp only at ha_sp ha_mk
   rw [ml a (fun e he => by
    rw [u4_eb e (hlt e he)]
    have hre:=hri_all e he
    rintro rfl;rw [BVN (by om)] at ha_mk;om),
    m2,m1,if_neg (by rintro rfl;om)]
 · intro e he
   dsimp only
   intro huniq
   have hme:=u4_eb e (hlt e he)
   simpa [hme] using hmark e he (fun e' he' hne => by
    rw [u4_eb e' (hlt e' he'),hme];exact huniq e' he' hne)
 · intro y hy hne
   rw [ml _ (fun e he heq => by
    rw [u4_eb e (hlt e he)] at heq
    have hre:=hri_all e he
    have htn:=congrArg BitVec.toNat heq
    rw [BVN (by om),BVN (by om)] at htn
    exact hne e he (by om)),
    m2,m1,if_neg (hne_sp_lo _ (by om))]
shrincs_block s54Tw0:=rawRun {} (CODE_ms_twins.take 1) S54_PC_ms_twins 4
shrincs_block s54Tw1:=rawRun {} ((CODE_ms_twins.drop 2).take 4) (S54_PC_ms_twins+8#64) 8
theorem s54_ms_twins_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_twins)
    (eb m:Nat) (hm:m ≤ 22528)
    (hsp:safeAccessValid (s.getReg .x2+120#64) 8=true)
    (hsp_hi:VM_HI ≤ (s.getReg .x2+120#64).toNat)
    (hok0:safeAccessValid (s.getReg .x9) 8=true) (hok8:safeAccessValid (s.getReg .x9+8#64) 8=true)
    (hne0:s.getReg .x9 ≠ s.getReg .x2+120#64) (hne8:s.getReg .x9+8#64 ≠ s.getReg .x2+120#64)
    (heb:s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9)=W64 eb)
    (hs9:s.getReg .x25=W64 m)
    (g:Tw.Geo MS_SA MS_SB eb m) :
    ∃ t k cyc,k ≤ Nat.clog 2 m*(16*m+21)+36*m+14 /\
     cyc ≤ Nat.clog 2 m*(16*m+21)+36*m+17 /\
     SafeSteps s54KgImage s k cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x17=(if ∃ j < m,Dup (keyAt s eb) m j then 1#64 else 0#64) /\
     (∀ j < m,
      t.getMem (W64 (eb+24*j))=s.getMem (W64 (eb+24*j)) /\
      t.getMem (W64 (eb+24*j+8))=s.getMem (W64 (eb+24*j+8)) /\
      t.getMem (W64 (eb+24*j+16)) =
       if Dup (keyAt s eb) m j then s.getMem (W64 (eb+24*j+16)) ||| Tw.tbit
       else s.getMem (W64 (eb+24*j+16))) /\
     RegsPreserved leafClob s t /\
     MemEqOutside [((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8),
      (MS_SA,MS_SA+8*m),(MS_SB,MS_SB+8*m),(eb,eb+24*m)] s t:=by
 have h1:=symRun_safe_sound (ht:=tTw0 s 0 hsp_hi) s54Tw0
  (by have h:=CodeAt.sub codeAt_ms_twins 0 1 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54Tw0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval];exact hsp)
 set u1:=s54Tw0.res.toState s with hu1
 have r1:∀ r,u1.getReg r=s.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp)
 have m1:∀ a,u1.getMem a=if a=s.getReg .x2+120#64 then s.getReg .x1 else s.getMem a:=by
  intro a;simp only [hu1,Result.toState,SGM,s54Tw0.res,memEval,Addr.eval,E.eval];rfl
 obtain ⟨u2,st_c,pu2,ra2,ra2_a,rc,mc⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_base) (CodeAt.sub codeAt_ms_twins 1 1 (by decide +kernel)) rfl (by dc) u1 rfl
 obtain ⟨u3,st_b,pu3,u3_a3,rb,mb⟩ :=
  s54_ms_base_safe u2 pu2
   (by rw [rc .x9 (by dc),r1 .x9];exact hok0)
   (by rw [rc .x9 (by dc),r1 .x9];exact hok8)
 have pu3':u3.pc=S54_PC_ms_twins+8#64:=by rw [pu3,ra2_a];dc
 have u3_eb:u3.getReg .x13=W64 eb:=by
  rw [u3_a3,rc .x9 (by dc),rc .x8 (by dc),r1 .x9,r1 .x8,mc,mc,m1,m1,
   if_neg hne8,if_neg hne0];exact heb
 have h2:=symRun_safe_sound s54Tw1 (CodeAt.sub codeAt_ms_twins 2 4 (by decide +kernel)) u3 pu3' (by
  simp only [Result.obligsSafe,s54Tw1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   rb .x2 (by dc),rc .x2 (by dc),r1 .x2]
  exact hsp)
 set u4:=s54Tw1.res.toState u3 with hu4
 have r2:RegsPreserved [.x1,.x10,.x11,.x17] u3 u4:=SymState.regsPreserved rfl u3 _
 have m2:∀ a,u4.getMem a=u1.getMem a:=fun a =>
  (SymState.memEq_of_nil rfl u3 _ a).trans ((mb a).trans (mc a))
 have u4_ra:u4.getReg .x1=s.getReg .x1:=by
  simp only [hu4,Result.toState,SGR,s54Tw1.res,RegFile.get,E.eval,
   BinOp.eval,rb .x2 (by dc),rc .x2 (by dc),r1 .x2,mb,mc,m1,if_pos rfl]
  rfl
 obtain ⟨t,ks,hks,st_s,t17,hmark,pt,r_s,m_s⟩ :=
  Tw.sort_spec codeAt_s54Kg_sort g rfl
   ((r2 .x25 (by dc)).trans ((rb .x25 (by dc)).trans ((rc .x25 (by dc)).trans ((r1 .x25).trans hs9))))
   rfl rfl ((r2 .x13 (by dc)).trans u3_eb) rfl
 have hdup_eq:∀ j < m,Dup (keyAt u4 eb) m j <-> Dup (keyAt s eb) m j:=by
  have hk:∀ x < m,keyAt u4 eb x=keyAt s eb x:=by
   intro x hx;unfold keyAt
   have heB:=g.eB
   have hH:VM_HI=0xfc0000:=rfl
   have hne1:W64 (eb+24*x) ≠ s.getReg .x2+120#64:=by
    intro he;have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;om
   have hne2:W64 (eb+24*x+8) ≠ s.getReg .x2+120#64:=by
    intro he;have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;om
   rw [m2,m2,m1,m1,if_neg hne1,if_neg hne2]
  intro j hj;unfold Dup
  constructor
  · rintro ⟨x,hx,hne,he⟩;exact ⟨x,hx,hne,by rw [← hk x hx,← hk j hj];exact he⟩
  · rintro ⟨x,hx,hne,he⟩;exact ⟨x,hx,hne,by rw [hk x hx,hk j hj];exact he⟩
 have htw0_s:s54Tw0.res.steps=1:=rfl
 have htw0_c:s54Tw0.res.cycles=1:=rfl
 have htw1_s:s54Tw1.res.steps=4:=rfl
 have htw1_c:s54Tw1.res.cycles=4:=rfl
 refine ⟨t,1+1+5+4+ks,1+1+8+4+ks,by om,by om,
  ((((h1.trans st_c).trans st_b).trans h2).trans st_s).of_eq rfl rfl,
  pt.trans (congrArg (· &&& ~~~1#64) u4_ra),?_,?_,?_,?_⟩
 · rw [t17]
   by_cases hex:∃ j < m,Dup (keyAt s eb) m j
   · rw [if_pos hex,if_pos (by obtain ⟨j,hj,hd⟩:=hex;exact ⟨j,hj,(hdup_eq j hj).mpr hd⟩)]
   · rw [if_neg hex,if_neg (by rintro ⟨j,hj,hd⟩;exact hex ⟨j,hj,(hdup_eq j hj).mp hd⟩)]
 · intro j hj
   have heB:=g.eB
   have hH:VM_HI=0xfc0000:=rfl
   have hne:∀ k < 3,W64 (eb+24*j+8*k) ≠ s.getReg .x2+120#64:=by
    intro k hk he;have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;om
   obtain ⟨hm0,hm8,hm16⟩:=hmark j hj
   refine ⟨hm0.trans ((m2 _).trans ((m1 _).trans (if_neg (hne 0 (by dc))))),
    hm8.trans ((m2 _).trans ((m1 _).trans (if_neg (hne 1 (by dc))))),?_⟩
   rw [hm16,m2,m1,if_neg (hne 2 (by dc))]
   by_cases hd:Dup (keyAt s eb) m j
   · rw [if_pos hd,if_pos ((hdup_eq j hj).mpr hd)]
   · rw [if_neg hd,if_neg (fun h => hd ((hdup_eq j hj).mp h)),BitVec.or_zero]
 · intro r hr
   by_cases h1r:r=.x1
   · subst h1r;exact (r_s .x1 hr).trans u4_ra
   · have hrc1:r ≠ .x1:=h1r
     exact (r_s r hr).trans ((r2 r (by
         intro h;rcases List.mem_cons.mp h with rfl | h
         · exact hrc1 rfl
         · exact hr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl <;> dc))).trans
      ((rb r (by intro h;exact hr (by simp at h;rcases h with rfl | rfl | rfl <;> dc))).trans
       ((rc r (by simp [h1r])).trans (r1 r))))
 · intro a ha
   rw [m_s a (fun r hr => ha r (by simp at hr ⊢;tauto)),m2,m1,if_neg]
   rintro rfl
   have hsp0:=ha ((s.getReg .x2+120#64).toNat,(s.getReg .x2+120#64).toNat+8) (by simp)
   dsimp only at hsp0;om
shrincs_block s54PrA:=rawRun {} (CODE_ms_pair.take 6) S54_PC_ms_pair 10
shrincs_block s54PrB:=rawRun {} ((CODE_ms_pair.drop 6).take 3) (S54_PC_ms_pair+24#64) 6
theorem s54_ms_pair_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_pair)
    (hok8:safeAccessValid (s.getReg .x24+8#64) 8=true)
    (hok16:safeAccessValid (s.getReg .x24+16#64) 8=true)
    (hok24:safeAccessValid (s.getReg .x24+24#64) 8=true) :
    ∃ t k,k ≤ 10 /\ SafeSteps s54KgImage s k k t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     (let p0:=s.getMem (s.getReg .x24+16#64)
      let p1:=s.getMem (s.getReg .x24+24#64)+18446744073709551615#64
      let odd:=(s.getMem (s.getReg .x24+8#64) &&& 1#64) ≠ 0#64
      t.getReg .x10=(if odd then p0 else p1) /\
      t.getReg .x11=(if odd then p1 else p0)) /\
     RegsPreserved [.x5,.x6,.x10,.x11] s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have h1:=symRun_safe_sound s54PrA
  (by have h:=CodeAt.sub codeAt_ms_pair 0 6 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54PrA.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]
   exact ⟨hok8,hok24,hok16⟩)
 set u:=s54PrA.res.toState s with hu
 have r1:RegsPreserved [.x5,.x10,.x11] s u:=SymState.regsPreserved rfl s _
 have m1:∀ a,u.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 by_cases hodd:(s.getMem (s.getReg .x24+8#64) &&& 1#64) ≠ 0#64
 · have pu:u.pc=S54_PC_ms_pair+W64 (4*9):=by
    simp only [hu,Result.toState,SPC,s54PrA.res,E.eval,BinOp.eval,CmpOp.eval,
     bne_iff_ne,ne_eq,hodd,not_false_eq_true,ite_true]
    rfl
   have hret:=SafeSteps.of_ret codeAt_ms_pair 9 rfl u pu
   refine ⟨_,7,by om,(h1.trans hret).of_eq rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64=_;rw [r1 .x1 (by dc)],
    ⟨by rw [if_pos hodd];rfl,by rw [if_pos hodd];rfl⟩,
    fun r hr => (MGR ..).trans (r1 r (by simp at hr ⊢;tauto)),
    fun a => (MGM ..).trans (m1 a)⟩
 · have hz:(s.getMem (s.getReg .x24+8#64) &&& 1#64)=0#64:=Classical.not_not.mp hodd
   have pu:u.pc=S54_PC_ms_pair+24#64:=by
    simp only [hu,Result.toState,SPC,s54PrA.res,E.eval,BinOp.eval,CmpOp.eval,hz]
    rfl
   have h2:=symRun_safe_sound s54PrB (CodeAt.sub codeAt_ms_pair 6 3 (by decide +kernel)) u pu trivial
   set v:=s54PrB.res.toState u with hv
   have hret:=SafeSteps.of_ret codeAt_ms_pair 9 rfl v rfl
   have r2:RegsPreserved [.x6,.x10,.x11] u v:=SymState.regsPreserved rfl u _
   refine ⟨_,10,le_rfl,((h1.trans h2).trans hret).of_eq rfl rfl,
    by change v.getReg .x1 &&& ~~~1#64=_;rw [r2 .x1 (by dc),r1 .x1 (by dc)],
    ⟨by rw [if_neg hodd];rfl,by rw [if_neg hodd];rfl⟩,
    fun r hr => (MGR ..).trans ((r2 r (by simp at hr ⊢;tauto)).trans (r1 r (by simp at hr ⊢;tauto))),
    fun a => (MGM ..).trans ((SymState.memEq_of_nil rfl u _ a).trans (m1 a))⟩
shrincs_block s54Np0:=rawRun { noAlias:=true } (CODE_ms_next_pair.take 4) S54_PC_ms_next_pair 6
shrincs_block s54Np1:=rawRun {} ((CODE_ms_next_pair.drop 5).take 4) (S54_PC_ms_next_pair+20#64) 6
shrincs_block s54Np2:=rawRun {} ((CODE_ms_next_pair.drop 9).take 1) (S54_PC_ms_next_pair+36#64) 4
shrincs_block s54Np3:=rawRun {} ((CODE_ms_next_pair.drop 10).take 2) (S54_PC_ms_next_pair+40#64) 4
shrincs_block s54Np4:=rawRun {} ((CODE_ms_next_pair.drop 13).take 2) (S54_PC_ms_next_pair+52#64) 4
theorem s54_ms_next_pair_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_next_pair)
    (kind layer idx1 idx2 step:Nat) (l r:Node) (p0 p1 ebL ebR:Nat)
    (hgp:s.getReg .x3=0x1000#64) (hs2:s.getReg .x18=24#64)
    (hz8:s.getMem 0x1008#64=0#64) (hz48:s.getMem 0x1030#64=0#64) (hz56:s.getMem 0x1038#64=0#64)
    (hlhi:nodeHiBit l=0) (hrhi:nodeHiBit r=0)
    (ha0:s.getReg .x10=W64 p0) (ha1:s.getReg .x11=W64 p1)
    (hp0:p0 < 2 ^ 16) (hp1:p1 < 2 ^ 16)
    (hsp_lo:VM_HI ≤ (s.getReg .x2).toNat) (hsp_hi:(s.getReg .x2).toNat+144 ≤ MEMORY_BYTES)
    (hsp8:(s.getReg .x2).toNat % 8=0)
    (hrow48:safeAccessValid (s.getReg .x9+48#64) 8=true)
    (hrow64:safeAccessValid (s.getReg .x9+64#64) 8=true)
    (hrow72:safeAccessValid (s.getReg .x9+72#64) 8=true)
    (hrow_sep:∀ k ∈ [48,64,72],
     s.getReg .x9+W64 k ≠ s.getReg .x2+120#64 /\
     s.getReg .x9+W64 k ≠ s.getReg .x2+128#64 /\
     s.getReg .x9+W64 k ≠ s.getReg .x2+136#64)
    (hebL:((s.getReg .x8 <<< 1)*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64)) +
     W64 p0*24#64=W64 ebL)
    (hebR:((s.getReg .x8 <<< 1)*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64)) +
     W64 p1*24#64+s.getMem (s.getReg .x9+72#64)=W64 ebR)
    (hebL8:ebL % 8=0) (hebL_hi:ebL+24 ≤ VM_LO)
    (hebR8:ebR % 8=0) (hebR_hi:ebR+24 ≤ VM_LO)
    (hsa8:(s.getReg .x24).toNat % 8=0) (hsa_lo:0x1060 ≤ (s.getReg .x24).toNat)
    (hsa_hi:(s.getReg .x24).toNat+32 ≤ VM_LO)
    (hne_row48_sa:s.getReg .x9+48#64 ≠ s.getReg .x24+24#64)
    (hsa_eL:s.getReg .x24+24#64 ≠ W64 ebL /\ s.getReg .x24+24#64 ≠ W64 (ebL+8))
    (hsa_eR:s.getReg .x24+24#64 ≠ W64 ebR /\ s.getReg .x24+24#64 ≠ W64 (ebR+8))
    (hl0:s.getMem (W64 ebL)=nodeLo0 l) (hl1:s.getMem (W64 (ebL+8))=nodeLo1 l)
    (hr0:s.getMem (W64 ebR)=nodeLo0 r) (hr1:s.getMem (W64 (ebR+8))=nodeLo1 r)
    (hhdr:(s.getReg .x8 <<< 16)+s.getMem (s.getReg .x9+48#64)=packHdr0 0 kind layer idx1 idx2 step 0) :
    let q:=wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l,r]
    let odd:=(s.getMem (s.getReg .x24+8#64) &&& 1#64) ≠ 0#64
    let nxtAddr:=if odd then ebR else ebL
    SafeSimRun s54KgImage s (hQuery q) 60 (fun t ans c =>
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
     t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
     t.getReg .x12=W64 (p0+p1*2 ^ 16) /\
     t.getMem (s.getReg .x24+24#64) =
      W64 ((s.getMem (W64 (nxtAddr+16))).toNat / 2 ^ 32 % 2 ^ 16) /\
     t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] s t /\
     MemEqOutside [((s.getReg .x2).toNat+120,(s.getReg .x2).toNat+144),
      ((s.getReg .x24).toNat+24,(s.getReg .x24).toNat+32),
      (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
     c.steps ≤ 60 /\ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES+72 /\ c.blocks=1 /\ c.calls=1):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hH:VM_HI=0xfc0000:=rfl
 have hsp_ok:∀ k,k ∈ [120,128,136] -> safeAccessValid (s.getReg .x2+W64 k) 8=true:=by
  intro k hk
  have hlt:k ≤ 136:=by simp at hk;rcases hk with rfl | rfl | rfl <;> om
  have hk8:k % 8=0:=by simp at hk;rcases hk with rfl | rfl | rfl <;> dc
  have:=ok_hi (a:=(s.getReg .x2).toNat+k) (by om) (by om) (by om)
  rwa [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
 have hpack:W64 p0 ||| (W64 p1 <<< 16)=W64 (p0+p1*2 ^ 16):=by
  apply BVE
  rw [BitVec.toNat_or,bv_shl_ofNat_64 (by dc) (by om),BVN (by om),
   BVN (by om),BVN (by om),
   show p1*2 ^ 16=p1 <<< 16 from (Nat.shiftLeft_eq ..).symm,
   nat_lor_eq_add_of_shift hp0,Nat.shiftLeft_eq]
 have h0:=symRun_safe_sound (ht:=tNp0 s 0 hsp_lo hsp_hi) s54Np0
  (by have h:=CodeAt.sub codeAt_ms_next_pair 0 4 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54Np0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]
   exact ⟨hsp_ok 128 (by simp),hsp_ok 136 (by simp)⟩)
 set u0:=s54Np0.res.toState s with hu0
 have r0:RegsPreserved [.x6] s u0:=SymState.regsPreserved rfl s _
 have m0:∀ a,u0.getMem a =
     if a=s.getReg .x2+128#64 then W64 (p0+p1*2 ^ 16)
     else if a=s.getReg .x2+136#64 then s.getReg .x1 else s.getMem a:=by
  intro a
  simp only [hu0,Result.toState,SGM,s54Np0.res,memEval,Addr.eval,E.eval,
   BinOp.eval,show (16#64:Word).toNat % 64=16 from rfl,ha0,ha1,hpack]
  rfl
 obtain ⟨u1,st_c1,pu1,ra1,ra1_a,rc1,mc1⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_kids) (CodeAt.sub codeAt_ms_next_pair 4 1 (by decide +kernel)) rfl (by dc) u0 rfl
 obtain ⟨u2,st_k,pu2,u2_a0,u2_a1,rk,mk⟩ :=
  s54_ms_kids_safe u1 pu1 ((rc1 .x18 (by dc)).trans ((r0 .x18 (by dc)).trans hs2))
   (by rw [rc1 .x9 (by dc),r0 .x9 (by dc)];exact hrow64)
   (by rw [rc1 .x9 (by dc),r0 .x9 (by dc)];exact hrow72)
 have pu2':u2.pc=S54_PC_ms_next_pair+20#64:=by rw [pu2,ra1_a];dc
 have r02:RegsPreserved [.x1,.x6,.x10,.x11,.x28,.x29] s u2 :=
  (r0.trans rc1 (c:=[.x1,.x6]) (by dc) (by dc)).trans rk (by dc) (by dc)
 have m02:∀ a,u2.getMem a=u0.getMem a:=fun a => (mk a).trans (mc1 a)
 have hne_sp_lo:∀ a:Word,a.toNat < VM_LO -> a ≠ s.getReg .x2+128#64 /\ a ≠ s.getReg .x2+136#64:=by
  intro a ha
  have hsp128:(s.getReg .x2+128#64).toNat=(s.getReg .x2).toNat+128:=by
   rw [BVA];simp only [BVO];om
  have hsp136:(s.getReg .x2+136#64).toNat=(s.getReg .x2).toNat+136:=by
   rw [BVA];simp only [BVO];om
  exact ⟨fun he => by rw [he,hsp128] at ha;om,fun he => by rw [he,hsp136] at ha;omega⟩
 have hu2_ebL:u2.getReg .x10=W64 ebL:=by
  rw [u2_a0,rc1 .x8 (by dc),rc1 .x9 (by dc),rc1 .x10 (by dc),
   r0 .x8 (by dc),r0 .x9 (by dc),r0 .x10 (by dc),ha0,
   mc1,mc1,m0,m0,if_neg (hrow_sep 72 (by simp)).2.1,if_neg (hrow_sep 72 (by simp)).2.2,
   if_neg (hrow_sep 64 (by simp)).2.1,if_neg (hrow_sep 64 (by simp)).2.2]
  exact hebL
 have hu2_ebR:u2.getReg .x11=W64 ebR:=by
  rw [u2_a1,rc1 .x8 (by dc),rc1 .x9 (by dc),rc1 .x11 (by dc),
   r0 .x8 (by dc),r0 .x9 (by dc),r0 .x11 (by dc),ha1,
   mc1,mc1,m0,m0,if_neg (hrow_sep 72 (by simp)).2.1,if_neg (hrow_sep 72 (by simp)).2.2,
   if_neg (hrow_sep 64 (by simp)).2.1,if_neg (hrow_sep 64 (by simp)).2.2]
  exact hebR
 have h1:=symRun_safe_sound s54Np1 (CodeAt.sub codeAt_ms_next_pair 5 4 (by decide +kernel)) u2 pu2' (by
  simp only [Result.obligsSafe,s54Np1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   r02 .x24 (by dc)]
  have:=ok_lo (a:=(s.getReg .x24).toNat+8) (by om) (by om)
  rwa [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this)
 set u3:=s54Np1.res.toState u2 with hu3
 have r1:RegsPreserved [.x5,.x6] u2 u3:=SymState.regsPreserved rfl u2 _
 have m1:∀ a,u3.getMem a=u0.getMem a:=fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m02 a)
 have hsa8_val:u2.getMem (u2.getReg .x24+8#64)=s.getMem (s.getReg .x24+8#64):=by
  rw [r02 .x24 (by dc),m02,m0]
  have hlt:(s.getReg .x24+8#64).toNat < VM_LO:=by
   rw [BVA];simp only [BVO];om
  rw [if_neg (hne_sp_lo _ hlt).1,if_neg (hne_sp_lo _ hlt).2]
 set odd:=(s.getMem (s.getReg .x24+8#64) &&& 1#64) ≠ 0#64 with hodd_def
 set nxtAddr:=if odd then ebR else ebL with hnxt_def
 obtain ⟨u4,k4,hk4,st4,pu4,u4_t1,r4,m4⟩ :
     ∃ u4 k4,k4 ≤ 5 /\ SafeSteps s54KgImage u2 k4 k4 u4 /\ u4.pc=S54_PC_ms_next_pair+40#64 /\
      u4.getReg .x6=W64 nxtAddr /\
      RegsPreserved [.x5,.x6] u2 u4 /\ (∀ a,u4.getMem a=u0.getMem a):=by
  by_cases ho:odd
  · have pu3:u3.pc=S54_PC_ms_next_pair+40#64:=by
     simp only [hu3,Result.toState,SPC,s54Np1.res,E.eval,BinOp.eval,CmpOp.eval,
      hsa8_val,bne_iff_ne,ne_eq]
     rw [if_pos ho];rfl
    refine ⟨u3,4,by om,h1,pu3,by
     rw [hnxt_def,if_pos ho];exact hu2_ebR,r1,m1⟩
  · have hz:(s.getMem (s.getReg .x24+8#64) &&& 1#64)=0#64:=Classical.not_not.mp ho
    have pu3:u3.pc=S54_PC_ms_next_pair+36#64:=by
     simp only [hu3,Result.toState,SPC,s54Np1.res,E.eval,BinOp.eval,CmpOp.eval,
      hsa8_val,hz]
     rfl
    have h2:=symRun_safe_sound s54Np2 (CodeAt.sub codeAt_ms_next_pair 9 1 (by decide +kernel)) u3 pu3 trivial
    refine ⟨s54Np2.res.toState u3,5,le_rfl,(h1.trans h2).of_eq rfl rfl,rfl,
     by rw [hnxt_def,if_neg ho]
        simp only [Result.toState,SGR,s54Np2.res,RegFile.get,E.eval,
         r1 .x10 (by dc),hu2_ebL],
     r1.trans (SymState.regsPreserved (clob:=[.x5,.x6]) (st:=s54Np2.res.st) (by dc) u3 _) (by dc) (by dc),
     fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m1 a)⟩
 have hnxt8:nxtAddr % 8=0:=by rw [hnxt_def];split <;> assumption
 have hnxt_hi:nxtAddr+24 ≤ VM_LO:=by rw [hnxt_def];split <;> assumption
 have h3:=symRun_safe_sound (ht:=tNp3 u4 0 (by rw [r4 .x24 (by dc),r02 .x24 (by dc)];exact hsa_hi)) s54Np3 (CodeAt.sub codeAt_ms_next_pair 10 2 (by decide +kernel)) u4 pu4 (by
  simp only [Result.obligsSafe,s54Np3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   u4_t1,r4 .x24 (by dc),r02 .x24 (by dc)]
  refine ⟨?_,?_,?_⟩
  · have:=ok_lo (a:=(s.getReg .x24).toNat+24) (by om) (by om)
    rwa [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
  · rw [BVN (by om)];om
  · rw [← BitVec.ofNat_add];exact ok_sub_lo (by om) (by om))
 set u5:=s54Np3.res.toState u4 with hu5
 have r5:RegsPreserved [.x6] u4 u5:=SymState.regsPreserved rfl u4 _
 have hnxt_val:(extractHalfword (u4.getMem (W64 nxtAddr+16#64)) 2).zeroExtend 64 =
     W64 ((s.getMem (W64 (nxtAddr+16))).toNat / 2 ^ 32 % 2 ^ 16):=by
  apply BVE
  rw [extractHalfword_zeroExtend_toNat,← BitVec.ofNat_add,m4,m0]
  have hlt:(W64 (nxtAddr+16)).toNat < VM_LO:=by
   rw [BVN (by om)];om
  rw [if_neg (hne_sp_lo _ hlt).1,if_neg (hne_sp_lo _ hlt).2,
   BVN (by
    have:=Nat.mod_lt ((s.getMem (W64 (nxtAddr+16))).toNat / 2 ^ 32) (by decide:0 < 2 ^ 16);om)]
 have m5:∀ a,u5.getMem a =
     if a=s.getReg .x24+24#64 then
      W64 ((s.getMem (W64 (nxtAddr+16))).toNat / 2 ^ 32 % 2 ^ 16)
     else u0.getMem a:=by
  intro a
  simp only [hu5,Result.toState,SGM,s54Np3.res,memEval,Addr.eval,E.eval,
   BinOp.eval,UnOp.eval,LoadKind.fromWord,show (4 / 2:Nat)=2 from rfl,
   u4_t1,r4 .x24 (by dc),r02 .x24 (by dc)]
  rw [hnxt_val]
  simp only [m4]
 obtain ⟨u6,st_c2,pu6,ra2,ra2_a,rc2,mc2⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_hjoin) (CodeAt.sub codeAt_ms_next_pair 12 1 (by decide +kernel)) rfl (by dc) u5 rfl
 have r04:RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x28,.x29] s u4 :=
  r02.trans r4 (by dc) (by dc)
 have r05:RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x28,.x29] s u5 :=
  r04.trans r5 (by dc) (by dc)
 have r06:RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x28,.x29] s u6 :=
  r05.trans rc2 (by dc) (by dc)
 have u6_a0:u6.getReg .x10=W64 ebL :=
  (rc2 .x10 (by dc)).trans ((r5 .x10 (by dc)).trans ((r4 .x10 (by dc)).trans hu2_ebL))
 have u6_a1:u6.getReg .x11=W64 ebR :=
  (rc2 .x11 (by dc)).trans ((r5 .x11 (by dc)).trans ((r4 .x11 (by dc)).trans hu2_ebR))
 have hsp120_toNat:(s.getReg .x2+120#64).toNat=(s.getReg .x2).toNat+120:=by
  rw [BVA];simp only [BVO];om
 have hsp120_ne_lo:∀ a:Word,a.toNat < VM_LO -> a ≠ s.getReg .x2+120#64:=by
  intro a ha he;rw [he,hsp120_toNat] at ha;om
 have hsa_sep:∀ a,0x1000 ≤ a -> a < 0x1060 -> W64 a ≠ s.getReg .x24+24#64:=by
  intro a ha1 ha2 he
  have:=congrArg BitVec.toNat he
  rw [BVN (by om),BVA] at this
  simp only [BVO] at this;om
 have hHj:=s54_ms_hjoin_safe u6 pu6 kind layer idx1 idx2 step l r
  ((r06 .x3 (by dc)).trans hgp)
  (by rw [mc2,m5,if_neg (hsa_sep 0x1008 (by dc) (by dc)),m0,
        if_neg (hne_sp_lo _ (by dc)).1,if_neg (hne_sp_lo _ (by dc)).2];exact hz8)
  (by rw [mc2,m5,if_neg (hsa_sep 0x1030 (by dc) (by dc)),m0,
        if_neg (hne_sp_lo _ (by dc)).1,if_neg (hne_sp_lo _ (by dc)).2];exact hz48)
  (by rw [mc2,m5,if_neg (hsa_sep 0x1038 (by dc) (by dc)),m0,
        if_neg (hne_sp_lo _ (by dc)).1,if_neg (hne_sp_lo _ (by dc)).2];exact hz56)
  hlhi hrhi
  (by rw [r06 .x2 (by dc)];exact hsp_ok 120 (by simp))
  (by rw [r06 .x2 (by dc),hsp120_toNat];om)
  (by rw [r06 .x2 (by dc),hsp120_toNat];om)
  (by rw [u6_a0];exact ok_lo hebL8 (by om))
  (by rw [u6_a0,← BitVec.ofNat_add];exact ok_lo (by om) (by om))
  (by rw [u6_a1];exact ok_lo hebR8 (by om))
  (by rw [u6_a1,← BitVec.ofNat_add];exact ok_lo (by om) (by om))
  (by rw [r06 .x9 (by dc)];exact hrow48)
  (by rw [u6_a0,r06 .x2 (by dc)];exact hsp120_ne_lo _ (by rw [BVN (by om)];om))
  (by rw [u6_a0,r06 .x2 (by dc),← BitVec.ofNat_add];exact hsp120_ne_lo _ (by rw [BVN (by om)];om))
  (by rw [u6_a1,r06 .x2 (by dc)];exact hsp120_ne_lo _ (by rw [BVN (by om)];om))
  (by rw [u6_a1,r06 .x2 (by dc),← BitVec.ofNat_add];exact hsp120_ne_lo _ (by rw [BVN (by om)];om))
  (by rw [r06 .x9 (by dc),r06 .x2 (by dc)];exact (hrow_sep 48 (by simp)).1)
  (by rw [u6_a0,mc2,m5,if_neg hsa_eL.1.symm,m0,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).1,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).2];exact hl0)
  (by rw [u6_a0,← BitVec.ofNat_add,mc2,m5,if_neg hsa_eL.2.symm,m0,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).1,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).2];exact hl1)
  (by rw [u6_a1,mc2,m5,if_neg hsa_eR.1.symm,m0,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).1,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).2];exact hr0)
  (by rw [u6_a1,← BitVec.ofNat_add,mc2,m5,if_neg hsa_eR.2.symm,m0,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).1,
        if_neg (hne_sp_lo _ (by rw [BVN (by om)];om)).2];exact hr1)
  (by rw [r06 .x8 (by dc),r06 .x9 (by dc),mc2,m5,if_neg hne_row48_sa,m0,
        if_neg (hrow_sep 48 (by simp)).2.1,if_neg (hrow_sep 48 (by simp)).2.2];exact hhdr)
 refine SafeSimRun.conseq (SafeSimRun.steps_then ((((h0.trans st_c1).trans st_k).trans st4).trans (h3.trans st_c2))
  (SafeSimRun.then_steps_var (M:=3)
   (Q:=fun t ans c =>
    t.pc=s.getReg .x1 &&& ~~~1#64 /\
    t.getReg .x10=nodeLo0 (merkleNodeOf ans) /\
    t.getReg .x11=nodeLo1 (merkleNodeOf ans) /\
    t.getReg .x12=W64 (p0+p1*2 ^ 16) /\
    t.getMem (s.getReg .x24+24#64) =
     W64 ((s.getMem (W64 (nxtAddr+16))).toNat / 2 ^ 32 % 2 ^ 16) /\
    t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
    RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] s t /\
    MemEqOutside [((s.getReg .x2).toNat+120,(s.getReg .x2).toNat+144),
     ((s.getReg .x24).toNat+24,(s.getReg .x24).toNat+32),
     (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s t /\
    c=⟨36,38+ORACLE_QUERY_RISCV_CYCLES,1,1⟩)
   hHj ?_))
  (by
   have h0s:s54Np0.res.steps ≤ 4:=by dc
   have h3s:s54Np3.res.steps ≤ 2:=by dc
   om) ?_
 · rintro w ans c1 ⟨pw,w10,w11,_,wz8,wz48,wz56,rw1,mw1,hc1⟩ _
   subst hc1
   have pw':w.pc=S54_PC_ms_next_pair+52#64:=by rw [pw,ra2_a];dc
   have h4:=symRun_safe_sound s54Np4 (CodeAt.sub codeAt_ms_next_pair 13 2 (by decide +kernel)) w pw' (by
    simp only [Result.obligsSafe,s54Np4.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
     rw1 .x2 (by dc),r06 .x2 (by dc)]
    exact ⟨hsp_ok 136 (by simp),hsp_ok 128 (by simp)⟩)
   set t0:=s54Np4.res.toState w with ht0
   have hret:=SafeSteps.of_ret codeAt_ms_next_pair 15 rfl t0 rfl
   have r4':RegsPreserved [.x1,.x12] w t0:=SymState.regsPreserved rfl w _
   have m4':∀ a,t0.getMem a=w.getMem a:=SymState.memEq_of_nil rfl w _
   have hsp128_out:w.getMem (s.getReg .x2+128#64)=W64 (p0+p1*2 ^ 16):=by
    rw [mw1 _ (by intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
                  rw [r06 .x2 (by dc),hsp120_toNat] at hr
                  have h128:(s.getReg .x2+128#64).toNat=(s.getReg .x2).toNat+128:=by
                   rw [BVA];simp only [BVO];om
                  rcases hr with rfl | rfl | rfl | rfl <;> om),
     mc2,m5,if_neg (by
      intro he;have hlt:(s.getReg .x24+24#64).toNat < VM_LO:=by
       rw [BVA];simp only [BVO];om
      exact (hne_sp_lo _ hlt).1 he.symm),m0,if_pos rfl]
   have hsp136_out:w.getMem (s.getReg .x2+136#64)=s.getReg .x1:=by
    rw [mw1 _ (by intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
                  rw [r06 .x2 (by dc),hsp120_toNat] at hr
                  have h136:(s.getReg .x2+136#64).toNat=(s.getReg .x2).toNat+136:=by
                   rw [BVA];simp only [BVO];om
                  rcases hr with rfl | rfl | rfl | rfl <;> om),
     mc2,m5,if_neg (by
      intro he;have hlt:(s.getReg .x24+24#64).toNat < VM_LO:=by
       rw [BVA];simp only [BVO];om
      exact (hne_sp_lo _ hlt).2 he.symm),m0,if_neg (by
      intro he;have:=congrArg BitVec.toNat he
      rw [BVA,BVA] at this;simp only [BVO] at this;om),if_pos rfl]
   refine ⟨3,3,_,le_rfl,(h4.trans hret).of_eq rfl rfl,
    by change t0.getReg .x1 &&& ~~~1#64=_
       simp only [ht0,Result.toState,SGR,s54Np4.res,RegFile.get,E.eval,
        BinOp.eval,rw1 .x2 (by dc),r06 .x2 (by dc),hsp136_out],
    (MGR ..).trans ((r4' .x10 (by dc)).trans w10),
    (MGR ..).trans ((r4' .x11 (by dc)).trans w11),
    by simp only [MGR,ht0,Result.toState,SGR,s54Np4.res,
         RegFile.get,E.eval,BinOp.eval,rw1 .x2 (by dc),r06 .x2 (by dc),hsp128_out],
    by rw [MGM,m4',mw1 _ (by
         intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
         rw [r06 .x2 (by dc),hsp120_toNat] at hr
         have hlt:(s.getReg .x24+24#64).toNat < VM_LO:=by
          rw [BVA];simp only [BVO];om
         rcases hr with rfl | rfl | rfl | rfl
         · om
         · rw [BVA];simp only [BVO];om
         · rw [BVA];simp only [BVO];om
         · rw [BVA];simp only [BVO];om),
       mc2,m5,if_pos rfl],
    (MGM ..).trans ((m4' _).trans wz8),
    (MGM ..).trans ((m4' _).trans wz48),
    (MGM ..).trans ((m4' _).trans wz56),?_,?_,rfl⟩
   · intro r hr
     by_cases h1r:r=.x1
     · subst h1r
       simp only [MGR,ht0,Result.toState,SGR,s54Np4.res,
        RegFile.get,E.eval,BinOp.eval,rw1 .x2 (by dc),r06 .x2 (by dc),hsp136_out]
     · rw [MGR,
        r4' r (fun hm => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hm;rcases hm with rfl | rfl;exact h1r rfl;exact hr (by simp)),
        rw1 r (fun hm => hr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hm;rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)),
        r06 r (fun hm => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hm;rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h1r rfl | exact hr (by simp))]
   · intro a ha
     have ha_sp:=ha ((s.getReg .x2).toNat+120,(s.getReg .x2).toNat+144) (by simp)
     have ha_sa:=ha ((s.getReg .x24).toNat+24,(s.getReg .x24).toNat+32) (by simp)
     dsimp only at ha_sp ha_sa
     rw [MGM,m4',
      mw1 a (fun r hr => by
       simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
       rcases hr with rfl | rfl | rfl | rfl
       · rw [r06 .x2 (by dc),hsp120_toNat];dsimp only;om
       · exact ha (0x1000,0x1008) (by simp)
       · exact ha (0x1010,0x1030) (by simp)
       · exact ha (0x1040,0x1060) (by simp)),
      mc2,m5,if_neg (by
       rintro rfl;rw [BVA] at ha_sa;simp only [BVO] at ha_sa;om),
      m0,if_neg (by
       rintro rfl;rw [BVA] at ha_sp;simp only [BVO] at ha_sp;om),
      if_neg (by
       rintro rfl;rw [BVA] at ha_sp;simp only [BVO] at ha_sp;om)]
 · rintro t ans c ⟨c2,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,rfl⟩,_,rfl⟩ _
   refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,?_,?_,?_,?_⟩ <;>
    simp [ExecCost.add,s54Np0.res,s54Np3.res] <;> try om
shrincs_block s54Rd0:=rawRun { noAlias:=true } (CODE_ms_read.take 2) S54_PC_ms_read 4
shrincs_block s54Rd1:=rawRun {} ((CODE_ms_read.drop 3).take 2) (S54_PC_ms_read+12#64) 4
shrincs_block s54Rd2:=rawRun {} ((CODE_ms_read.drop 5).take 1) (S54_PC_ms_read+20#64) 4
shrincs_block s54Rd3:=rawRun {} ((CODE_ms_read.drop 6).take 2) (S54_PC_ms_read+24#64) 4
shrincs_block s54Rd4:=rawRun {} ((CODE_ms_read.drop 9).take 3) (S54_PC_ms_read+36#64) 6
shrincs_block s54Rd5:=rawRun {} ((CODE_ms_read.drop 12).take 1) (S54_PC_ms_read+48#64) 4
shrincs_block s54Rd6a:=rawRun {} ((CODE_ms_read.drop 13).take 5) (S54_PC_ms_read+52#64) 8
shrincs_block s54Rd6b:=rawRun { noAlias:=true } ((CODE_ms_read.drop 18).take 12) (S54_PC_ms_read+72#64) 16
theorem sib_no_xor (c:Nat) :
    (if c % 2=0 then c+1 else c - 1)=c ^^^ 1:=by
 apply Nat.eq_of_testBit_eq;intro k
 cases k with
 | zero =>
  rw [Nat.testBit_xor,Nat.testBit_zero,show Nat.testBit 1 0=true from rfl,Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · simp [h,Nat.add_mod]
  · have hc1:1 ≤ c:=by om
    simp [h,show (c - 1) % 2=0 by om]
 | succ k =>
  rw [Nat.testBit_xor,show Nat.testBit 1 (k+1)=false from by
      simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.one_lt_two_pow (by om:k+1 ≠ 0))],
   Bool.xor_false,Nat.testBit_succ,Nat.testBit_succ]
  split
  · next h => rw [show (c+1) / 2=c / 2 by om]
  · next h => rw [show (c - 1) / 2=c / 2 by om]
set_option maxHeartbeats 1200000 in
theorem s54_ms_read_safe (s:MachineState) (hpc:s.pc=S54_PC_ms_read)
    (c j eb bktC bktD m k sh stP nP sibHd:Nat) (v:Node)
    (hc_lo:2 ≤ c) (hc_hi:c < 824) (hj:j+1 < 2 ^ 16)
    (hm1:1 ≤ m) (hm20:m ≤ 2 ^ 20) (hk_lt:k < m) (hsh:sh < 64) (hstP:stP+1 < 2 ^ 64)
    (hs0:s.getReg .x8=W64 c) (hs2:s.getReg .x18=24#64)
    (hs6:s.getReg .x22=0x110000#64) (hs7:s.getReg .x23=206#64)
    (ha0:s.getReg .x10=W64 j)
    (hsp_lo:VM_HI ≤ (s.getReg .x2).toNat) (hsp_hi:(s.getReg .x2).toNat+144 ≤ MEMORY_BYTES)
    (hsp8:(s.getReg .x2).toNat % 8=0)
    (hrow_lo:VM_HI ≤ (s.getReg .x9).toNat) (hrow_hi:(s.getReg .x9).toNat+64 ≤ MEMORY_BYTES)
    (hrow8:(s.getReg .x9).toNat % 8=0)
    (hrow_sep:∀ idx < 8,
     s.getReg .x9+W64 (8*idx) ≠ s.getReg .x2+112#64 /\
     s.getReg .x9+W64 (8*idx) ≠ s.getReg .x2+136#64)
    (heb:s.getMem (s.getReg .x9+8#64)*W64 c+s.getMem (s.getReg .x9)=W64 eb)
    (hmk:c < 206 -> s.getMem (s.getReg .x9+24#64)=W64 (m+k*2 ^ 32) /\ k=2 ^ 64 % m)
    (hm_ge:206 ≤ c -> m=1)
    (hsh_val:s.getMem (s.getReg .x9+40#64)=W64 sh)
    (hbktC:(W64 c <<< sh)+s.getMem (s.getReg .x9+32#64)=W64 bktC)
    (hbktD:(W64 (c ^^^ 1) <<< sh)+s.getMem (s.getReg .x9+32#64)=W64 bktD)
    (heb8:eb % 8=0) (heb_hi:eb+24*(j+1) ≤ VM_LO)
    (hbC8:bktC % 8=0) (hbC_hi:bktC+8*m ≤ VM_LO)
    (hbD8:bktD % 8=0) (hbD_hi:bktD+8*m ≤ VM_LO)
    (hsa_sep:0x110000+32*(c / 2)+32 ≤ eb /\ 0x110000+32*(c / 2)+32 ≤ bktC /\
     0x110000+32*(c / 2)+32 ≤ bktD)
    (hCD_sep:bktC+8*m ≤ bktD \/ bktD+8*m ≤ bktC)
    (hv0:s.getMem (W64 (eb+24*j))=nodeLo0 v)
    (hv1:s.getMem (W64 (eb+24*j+8))=nodeLo1 v)
    (hvhi:nodeHiBit v=0)
    (hcur:let x:=v.toNat % m
     ∃ hd tl,hd < 2 ^ 16 /\ tl < 2 ^ 16 /\
      s.getMem (W64 (bktC+8*x))=W64 (hd+tl*2 ^ 32) /\
      (0 < tl -> eb+24*tl ≤ VM_LO /\ (eb+24*tl ≤ bktC \/ bktC+8*m ≤ eb) /\
       (eb+24*tl ≤ bktD \/ bktD+8*m ≤ eb)))
    (hsib_val:let x:=v.toNat % m
     ∃ sibTl,sibHd < 2 ^ 32 /\ sibTl < 2 ^ 32 /\
      s.getMem (W64 (bktD+8*x))=W64 (sibHd+sibTl*2 ^ 32))
    (hp_cnt:s.getMem (W64 (0x110000+32*(c / 2)))=W64 nP)
    (hp_st:s.getMem (W64 (0x110000+32*(c / 2)+8))=W64 stP) :
    let x:=v.toNat % m
    let bA:=bktC+8*x
    let tl:=(s.getMem (W64 bA)).toNat / 2 ^ 32
    let pA:=0x110000+32*(c / 2)
    ∃ t kst cyc,kst ≤ 75 /\ cyc ≤ 112 /\ SafeSteps s54KgImage s kst cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     t.getReg .x8=W64 (c / 2) /\
     t.getReg .x9=s.getReg .x9 - 64#64 /\
     t.getReg .x24=W64 pA /\
     t.getReg .x25=W64 nP /\
     t.getMem (W64 (pA+8))=W64 (stP+1) /\
     t.getMem (W64 (pA+16))=W64 j /\
     t.getMem (W64 (pA+24))=W64 sibHd /\
     t.getMem (W64 bA) =
      (if tl=0 then W64 ((j+1)+(j+1)*2 ^ 32)
       else W64 ((s.getMem (W64 bA)).toNat % 2 ^ 32+(j+1)*2 ^ 32)) /\
     (0 < tl -> t.getMem (W64 (eb+24*(tl - 1)+16)) =
      s.getMem (W64 (eb+24*(tl - 1)+16)) ||| (W64 (j+1) <<< 32)) /\
     RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x10,.x13,.x14,.x15,.x24,.x25,.x28,.x29,.x30,.x31] s t /\
     MemEqOutside ([((s.getReg .x2).toNat+112,(s.getReg .x2).toNat+144),
      (pA+8,pA+32),(bA,bA+8)] ++
      if 0 < tl then [(eb+24*(tl - 1)+16,eb+24*(tl - 1)+24)] else []) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hH:VM_HI=0xfc0000:=rfl
 have hsp_ok:∀ off,off ∈ [112,136] -> safeAccessValid (s.getReg .x2+W64 off) 8=true:=by
  intro off hoff
  have hlt:off ≤ 136:=by simp at hoff;rcases hoff with rfl | rfl <;> om
  have hk8:off % 8=0:=by simp at hoff;rcases hoff with rfl | rfl <;> dc
  have:=ok_hi (a:=(s.getReg .x2).toNat+off) (by om) (by om) (by om)
  rwa [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
 have hrow_ok:∀ idx < 8,safeAccessValid (s.getReg .x9+W64 (8*idx)) 8=true:=by
  intro idx hidx
  have:=ok_hi (a:=(s.getReg .x9).toNat+8*idx) (by om) (by om) (by om)
  rwa [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
 have hne_sp_lo:∀ a:Nat,a < VM_LO ->
     W64 a ≠ s.getReg .x2+112#64 /\ W64 a ≠ s.getReg .x2+136#64:=by
  intro a ha
  have h112:(s.getReg .x2+112#64).toNat=(s.getReg .x2).toNat+112:=by
   rw [BVA];simp only [BVO];om
  have h136:(s.getReg .x2+136#64).toNat=(s.getReg .x2).toNat+136:=by
   rw [BVA];simp only [BVO];om
  exact ⟨fun he => by have:=congrArg BitVec.toNat he;rw [BVN (by om),h112] at this;om,
         fun he => by have:=congrArg BitVec.toNat he;rw [BVN (by om),h136] at this;omega⟩
 have h0:=symRun_safe_sound (ht:=tRd0 s 0 hsp_lo hsp_hi) s54Rd0
  (by have h:=CodeAt.sub codeAt_ms_read 0 2 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54Rd0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]
   exact ⟨hsp_ok 112 (by simp),hsp_ok 136 (by simp)⟩)
 set u0:=s54Rd0.res.toState s with hu0
 have r0:∀ r,u0.getReg r=s.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp)
 have m0:∀ a,u0.getMem a =
     if a=s.getReg .x2+112#64 then W64 j
     else if a=s.getReg .x2+136#64 then s.getReg .x1 else s.getMem a:=by
  intro a;simp only [hu0,Result.toState,SGM,s54Rd0.res,memEval,Addr.eval,E.eval,ha0];rfl
 obtain ⟨u1,st_c1,pu1,ra1,ra1_a,rc1,mc1⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_base) (CodeAt.sub codeAt_ms_read 2 1 (by decide +kernel)) rfl (by dc) u0 rfl
 obtain ⟨u2,st_b,pu2,u2_a3,rb,mb⟩ :=
  s54_ms_base_safe u1 pu1
   (by rw [rc1 .x9 (by dc),r0 .x9];simpa using hrow_ok 0 (by dc))
   (by rw [rc1 .x9 (by dc),r0 .x9];exact hrow_ok 1 (by dc))
 have pu2':u2.pc=S54_PC_ms_read+12#64:=by rw [pu2,ra1_a];dc
 have r02:RegsPreserved [.x1,.x5,.x6,.x13] s u2:=fun r hr =>
  ((rc1.trans rb (c:=[.x1,.x5,.x6,.x13]) (by dc) (by dc)) r hr).trans (r0 r)
 have m02:∀ a,u2.getMem a=u0.getMem a:=fun a => (mb a).trans (mc1 a)
 have u2_eb:u2.getReg .x13=W64 eb:=by
  rw [u2_a3,rc1 .x9 (by dc),rc1 .x8 (by dc),r0 .x9,r0 .x8,hs0,mc1,mc1,m0,m0,
   if_neg (hrow_sep 1 (by dc)).1,if_neg (hrow_sep 1 (by dc)).2]
  have h0':=hrow_sep 0 (by dc)
  simp only [Nat.mul_zero,show W64 0=0#64 from rfl,BVZ] at h0'
  rw [if_neg h0'.1,if_neg h0'.2];exact heb
 have h1:=symRun_safe_sound s54Rd1 (CodeAt.sub codeAt_ms_read 3 2 (by decide +kernel)) u2 pu2' trivial
 set u3:=s54Rd1.res.toState u2 with hu3
 have r1:RegsPreserved [.x31] u2 u3:=SymState.regsPreserved rfl u2 _
 have m1:∀ a,u3.getMem a=u0.getMem a:=fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m02 a)
 obtain ⟨u4,k4,hk4,st4,pu4,u4_t6,u4_hz,u4_hnz,r4,m4⟩ :
     ∃ u4 k4,k4 ≤ 3 /\ SafeSteps s54KgImage u2 k4 k4 u4 /\ u4.pc=S54_PC_ms_read+24#64 /\
      (u4.getReg .x31=0#64 \/ u4.getReg .x31=W64 (m+k*2 ^ 32)) /\
      (u4.getReg .x31=0#64 -> m=1) /\
      (u4.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % m) /\
      RegsPreserved [.x31] u2 u4 /\ (∀ a,u4.getMem a=u0.getMem a):=by
  by_cases hlt:c < 206
  · have hult:BitVec.ult (u2.getReg .x8) (u2.getReg .x23)=true:=by
     rw [r02 .x8 (by dc),r02 .x23 (by dc),hs0,hs7]
     simp [BitVec.ult,BVN (by om:c < 2 ^ 64)];om
    have pu3:u3.pc=S54_PC_ms_read+20#64:=by
     simp only [hu3,Result.toState,SPC,s54Rd1.res,E.eval,CmpOp.eval,hult];rfl
    have h2:=symRun_safe_sound s54Rd2 (CodeAt.sub codeAt_ms_read 5 1 (by decide +kernel)) u3 pu3 (by
     simp only [Result.obligsSafe,s54Rd2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
      r1 .x9 (by dc),r02 .x9 (by dc)]
     exact hrow_ok 3 (by dc))
    have h3':=hrow_sep 3 (by dc)
    simp only [show W64 (8*3)=24#64 from rfl] at h3'
    have ht6_val:(s54Rd2.res.toState u3).getReg .x31=W64 (m+k*2 ^ 32):=by
     simp only [Result.toState,SGR,s54Rd2.res,RegFile.get,E.eval,
      BinOp.eval,r1 .x9 (by dc),r02 .x9 (by dc),m1,m0,if_neg h3'.1,if_neg h3'.2]
     exact (hmk hlt).1
    have hm_ne0:W64 (m+k*2 ^ 32) ≠ 0#64:=fun he => by
     have:=congrArg BitVec.toNat he;rw [BVN (by om)] at this;simp at this;om
    refine ⟨s54Rd2.res.toState u3,3,le_rfl,(h1.trans h2).of_eq rfl rfl,rfl,Or.inr ht6_val,
     fun h => absurd (ht6_val.symm.trans h) hm_ne0,fun _ => (hmk hlt).2,
     r1.trans (SymState.regsPreserved (clob:=[.x31]) (st:=s54Rd2.res.st) (by dc) u3 _) (by dc) (by dc),
     fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m1 a)⟩
  · have hult:BitVec.ult (u2.getReg .x8) (u2.getReg .x23)=false:=by
     rw [r02 .x8 (by dc),r02 .x23 (by dc),hs0,hs7]
     simp [BitVec.ult,BVN (by om:c < 2 ^ 64)];om
    have pu3:u3.pc=S54_PC_ms_read+24#64:=by
     simp only [hu3,Result.toState,SPC,s54Rd1.res,E.eval,CmpOp.eval,hult];rfl
    have hge:206 ≤ c:=by om
    refine ⟨u3,2,by om,h1,pu3,Or.inl rfl,fun _ => hm_ge hge,fun h => absurd rfl h,r1,m1⟩
 have h3:=symRun_safe_sound s54Rd3 (CodeAt.sub codeAt_ms_read 6 2 (by decide +kernel)) u4 pu4 (by
  simp only [Result.obligsSafe,s54Rd3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   r4 .x9 (by dc),r02 .x9 (by dc)]
  exact hrow_ok 4 (by dc))
 set u5:=s54Rd3.res.toState u4 with hu5
 have r5:RegsPreserved [.x14,.x15] u4 u5:=SymState.regsPreserved rfl u4 _
 have m5:∀ a,u5.getMem a=u0.getMem a:=fun a => (SymState.memEq_of_nil rfl u4 _ a).trans (m4 a)
 obtain ⟨u8,st_c3,pu8,ra3,ra3_a,rc3,mc3⟩ :=
  s54_call_safe (tgt:=S54_PC_ms_link) (CodeAt.sub codeAt_ms_read 8 1 (by decide +kernel)) rfl (by dc) u5 rfl
 have r04:RegsPreserved [.x1,.x5,.x6,.x13,.x31] s u4:=r02.trans r4 (by dc) (by dc)
 have r05:RegsPreserved [.x1,.x5,.x6,.x13,.x14,.x15,.x31] s u5:=r04.trans r5 (by dc) (by dc)
 have r08:RegsPreserved [.x1,.x5,.x6,.x13,.x14,.x15,.x31] s u8:=r05.trans rc3 (by dc) (by dc)
 have m08:∀ a,u8.getMem a=u0.getMem a:=fun a => (mc3 a).trans (m5 a)
 have u5_a5:u5.getReg .x15=s.getMem (s.getReg .x9+32#64):=by
  simp only [hu5,Result.toState,SGR,s54Rd3.res,RegFile.get,E.eval,
   BinOp.eval,r4 .x9 (by dc),r02 .x9 (by dc),m4,m0,
   if_neg (hrow_sep 4 (by dc)).1,if_neg (hrow_sep 4 (by dc)).2]
 set x:=v.toNat % m with hx_def
 have hx_lt:x < m:=Nat.mod_lt _ hm1
 have u8_eb0:u8.getMem (W64 (eb+24*j))=nodeLo0 v:=by
  rw [m08,m0,if_neg (hne_sp_lo _ (by om)).1,if_neg (hne_sp_lo _ (by om)).2];exact hv0
 have u8_eb1:u8.getMem (W64 (eb+24*j+8))=nodeLo1 v:=by
  rw [m08,m0,if_neg (hne_sp_lo _ (by om)).1,if_neg (hne_sp_lo _ (by om)).2];exact hv1
 obtain ⟨hd,tl,hhd,htl,hmemB,htl_cur⟩:=hcur
 have u8_bC:u8.getMem (W64 (bktC+8*x))=W64 (hd+tl*2 ^ 32):=by
  rw [m08,m0,if_neg (hne_sp_lo _ (by om)).1,if_neg (hne_sp_lo _ (by om)).2];exact hmemB
 obtain ⟨u9,klk,clk,hklk,hclk,st_lk,pu9,u9_t5,u9_bC,u9_tl,rlk,mlk⟩ :=
  s54_ms_link_safe u8 pu8 c j 32 eb bktC m k sh v (by om) hj (Or.inl rfl) hm1 hm20 hk_lt hsh
   ((r08 .x8 (by dc)).trans hs0) ((r08 .x18 (by dc)).trans hs2) ((r08 .x10 (by dc)).trans ha0)
   ((rc3 .x13 (by dc)).trans ((r5 .x13 (by dc)).trans ((r4 .x13 (by dc)).trans u2_eb)))
   ((rc3 .x14 (by dc)).trans rfl)
   (by rcases u4_t6 with h | h <;> [left;right] <;> rw [rc3 .x31 (by dc),r5 .x31 (by dc),h])
   (fun h => u4_hz (by rwa [rc3 .x31 (by dc),r5 .x31 (by dc)] at h))
   (fun h => u4_hnz (by rwa [rc3 .x31 (by dc),r5 .x31 (by dc)] at h))
   (by rw [r08 .x9 (by dc),m08,m0,if_neg (hrow_sep 5 (by dc)).1,if_neg (hrow_sep 5 (by dc)).2]
       exact hsh_val)
   (by rw [r08 .x9 (by dc)];exact hrow_ok 5 (by dc))
   (by rw [rc3 .x15 (by dc),u5_a5];exact hbktC)
   heb8 heb_hi hbC8 hbC_hi u8_eb0 u8_eb1 hvhi
   ⟨hd,tl,hhd,htl,u8_bC,fun hp => ⟨(htl_cur hp).1,(htl_cur hp).2.1⟩⟩
 have pu9':u9.pc=S54_PC_ms_read+36#64:=by rw [pu9,ra3_a];dc
 have r09:RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x13,.x14,.x15,.x28,.x29,.x30,.x31] s u9 :=
  r08.trans rlk (by dc) (by dc)
 have htl_eq:(u8.getMem (W64 (bktC+8*x))).toNat / 2 ^ 32=tl:=by
  rw [u8_bC,BVN (by om)];om
 have htl_eq_s:(s.getMem (W64 (bktC+8*x))).toNat / 2 ^ 32=tl:=by
  rw [hmemB,BVN (by om)];om
 have h4:=symRun_safe_sound s54Rd4 (CodeAt.sub codeAt_ms_read 9 3 (by decide +kernel)) u9 pu9' trivial
 set u10:=s54Rd4.res.toState u9 with hu10
 have r10:RegsPreserved [.x5,.x6] u9 u10:=SymState.regsPreserved rfl u9 _
 have m10:∀ a,u10.getMem a=u9.getMem a:=SymState.memEq_of_nil rfl u9 _
 obtain ⟨u11,ks1,hks1,st_s1,pu11,u11_t0,rs1,ms1⟩ :
     ∃ u11 ks1,ks1 ≤ 4 /\ SafeSteps s54KgImage u9 ks1 ks1 u11 /\ u11.pc=S54_PC_ms_read+52#64 /\
      u11.getReg .x5=W64 (c ^^^ 1) /\
      RegsPreserved [.x5,.x6] u9 u11 /\ (∀ a,u11.getMem a=u9.getMem a):=by
  have hand:(u9.getReg .x8 &&& 1#64)=if c % 2=0 then 0#64 else 1#64:=by
   rw [r09 .x8 (by dc),hs0]
   apply BVE
   rw [BitVec.toNat_and,BVN (by om),show (1#64:Word).toNat=1 from rfl,
    show c &&& 1=c % 2 from Nat.and_one_is_mod c]
   split <;> simp <;> om
  by_cases hev:c % 2=0
  · have pu10:u10.pc=S54_PC_ms_read+52#64:=by
     simp only [hu10,Result.toState,SPC,s54Rd4.res,E.eval,BinOp.eval,CmpOp.eval,
      hand,if_pos hev]
     rfl
    refine ⟨u10,3,by om,h4,pu10,?_,r10,m10⟩
    rw [← sib_no_xor c,if_pos hev]
    simp only [hu10,Result.toState,SGR,s54Rd4.res,RegFile.get,E.eval,BinOp.eval,
     r09 .x8 (by dc),hs0];exact (BitVec.ofNat_add c 1).symm
  · have pu10:u10.pc=S54_PC_ms_read+48#64:=by
     simp only [hu10,Result.toState,SPC,s54Rd4.res,E.eval,BinOp.eval,CmpOp.eval,
      hand,if_neg hev]
     rfl
    have h5:=symRun_safe_sound s54Rd5 (CodeAt.sub codeAt_ms_read 12 1 (by decide +kernel)) u10 pu10 trivial
    refine ⟨s54Rd5.res.toState u10,4,le_rfl,(h4.trans h5).of_eq rfl rfl,rfl,?_,
     r10.trans (SymState.regsPreserved (clob:=[.x5]) rfl u10 _) (by dc) (by dc),
     fun a => (SymState.memEq_of_nil rfl u10 _ a).trans (m10 a)⟩
    rw [← sib_no_xor c,if_neg hev]
    simp only [Result.toState,SGR,s54Rd5.res,RegFile.get,E.eval,BinOp.eval,
     r10 .x8 (by dc),r09 .x8 (by dc),hs0]
    apply BVE
    rw [BVA,BVN (by om),BVN (by om)]
    simp only [BVO];om
 have h11_out:∀ a:Nat,a < VM_LO ->
     (a < bktC+8*x \/ bktC+8*x+8 ≤ a) ->
     (0 < tl -> a < eb+24*(tl - 1)+16 \/ eb+24*(tl - 1)+24 ≤ a) ->
     u11.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha haB haE
  rw [ms1,mlk _ (by
   intro r hr;rw [htl_eq] at hr
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rw [BVN (by om)]
   rcases hr with rfl | hr
   · exact haB
   · split at hr
     · next hp => simp only [List.mem_singleton] at hr;subst hr;exact haE hp
     · simp at hr),
   m08,m0,if_neg (hne_sp_lo a ha).1,if_neg (hne_sp_lo a ha).2]
 have u11_sh:u11.getMem (u11.getReg .x9+40#64)=W64 sh:=by
  rw [rs1 .x9 (by dc),r09 .x9 (by dc),ms1,mlk _ (by
   intro r hr
   have h9_hi:VM_HI ≤ (s.getReg .x9+40#64).toNat:=by
    rw [BVA];simp only [BVO];om
   rw [htl_eq] at hr
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | hr
   · dsimp only;om
   · split at hr
     · next hp =>
       simp only [List.mem_singleton] at hr;subst hr
       have:=(htl_cur hp).1;dsimp only;om
     · simp at hr),
   m08,m0,if_neg (hrow_sep 5 (by dc)).1,if_neg (hrow_sep 5 (by dc)).2]
  exact hsh_val
 have hu11_sib:(u11.getReg .x5 <<< ((u11.getMem (u11.getReg .x9+40#64)).toNat % 64)) +
     u11.getReg .x15+u11.getReg .x30=W64 (bktD+8*x):=by
  rw [u11_t0,u11_sh,BVN (by om),NML hsh,
   rs1 .x15 (by dc),rlk .x15 (by dc),rc3 .x15 (by dc),u5_a5,
   hbktD,rs1 .x30 (by dc),u9_t5,← BitVec.ofNat_add]
 have hu11_pA:u11.getReg .x22+((u11.getReg .x8 >>> ((1#64:Word).toNat % 64)) <<< ((5#64:Word).toNat % 64)) =
     W64 (0x110000+32*(c / 2)):=by
  rw [rs1 .x22 (by dc),r09 .x22 (by dc),hs6,rs1 .x8 (by dc),r09 .x8 (by dc),hs0,
   show (1#64:Word).toNat % 64=1 from rfl,show (5#64:Word).toNat % 64=5 from rfl]
  have hshr:(W64 c >>> 1:Word)=W64 (c / 2):=by
   apply BVE
   rw [BitVec.toNat_ushiftRight,BVN (by om),BVN (by om),
    Nat.shiftRight_eq_div_pow]
  rw [hshr,bv_shl_ofNat_64 (by dc) (by om),← BitVec.ofNat_add];congr 1;om
 have hsp_out:∀ off,off ∈ [112,136] -> u11.getMem (s.getReg .x2+W64 off) =
     if off=112 then W64 j else s.getReg .x1:=by
  intro off hoff
  have hk_hi:VM_HI ≤ (s.getReg .x2+W64 off).toNat:=by
   rw [BVA];simp only [BVO]
   rcases (by simpa using hoff:off=112 \/ off=136) with rfl | rfl <;> om
  rw [ms1,mlk _ (by
   intro r hr;rw [htl_eq] at hr
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | hr
   · dsimp only;om
   · split at hr
     · next hp =>
       simp only [List.mem_singleton] at hr;subst hr
       have:=(htl_cur hp).1;dsimp only;om
     · simp at hr),m08,m0]
  rcases (by simpa using hoff:off=112 \/ off=136) with rfl | rfl
  · simp
  · rw [if_neg (by
     intro he
     have:=congrArg BitVec.toNat he
     rw [BVA,BVA] at this
     simp only [BVO] at this
     om),if_pos rfl,if_neg (by dc)]
 have hpA_ne_sp:∀ o < 32,W64 (0x110000+32*(c / 2)+o) ≠ s.getReg .x2+136#64:=by
  intro o ho;exact (hne_sp_lo _ (by om)).2
 have h6a:=symRun_safe_sound s54Rd6a (CodeAt.sub codeAt_ms_read 13 5 (by decide +kernel)) u11 pu11 (by
  simp only [Result.obligsSafe,s54Rd6a.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   BinOp.eval,BVZ,show signExtend12 40#12=40#64 from rfl,hu11_sib]
  refine ⟨by rw [BVN (by om)];om,
   ok_sub_lo (a:=bktD+8*x) (w:=4) (by om) (by om),?_⟩
  rw [rs1 .x9 (by dc),r09 .x9 (by dc)];exact hrow_ok 5 (by dc))
 set u12:=s54Rd6a.res.toState u11 with hu12
 have r12:RegsPreserved [.x5,.x6] u11 u12:=SymState.regsPreserved rfl u11 _
 have m12:∀ a,u12.getMem a=u11.getMem a:=SymState.memEq_of_nil rfl u11 _
 obtain ⟨sibTl,hsibHd,hsibTl,hsibM⟩:=hsib_val
 have hu11_sibM:u11.getMem (W64 (bktD+8*x))=W64 (sibHd+sibTl*2 ^ 32):=by
  rw [h11_out (bktD+8*x) (by om) (by om) (fun hp => by have:=(htl_cur hp).2.2;om)];exact hsibM
 have hu12_t0:u12.getReg .x5=W64 sibHd:=by
  simp only [hu12,Result.toState,SGR,s54Rd6a.res,RegFile.get,E.eval,
   BinOp.eval,UnOp.eval,LoadKind.fromWord,show (0 / 4:Nat)=0 from rfl,BVZ,
   show signExtend12 40#12=40#64 from rfl,hu11_sib,hu11_sibM,extractWord32_0_ofNat hsibHd hsibTl]
 have hu12_pA:u12.getReg .x22+((u12.getReg .x8 >>> 1) <<< 5) =
     W64 (0x110000+32*(c / 2)):=by
  rw [r12 .x22 (by dc),r12 .x8 (by dc)]
  simpa [show (1#64:Word).toNat % 64=1 from rfl,show (5#64:Word).toNat % 64=5 from rfl] using hu11_pA
 have hsp112:=hsp_ok 112 (by simp)
 have hsp136:=hsp_ok 136 (by simp)
 have h6b:=symRun_safe_sound (ht:=tRd6b u12 _ hu12_pA (by om)) s54Rd6b (CodeAt.sub codeAt_ms_read 18 12 (by decide +kernel)) u12 rfl (by
  simp only [Result.obligsSafe,s54Rd6b.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   BinOp.eval,BVZ,show signExtend12 112#12=112#64 from rfl,
   show signExtend12 136#12=136#64 from rfl,show signExtend12 8#12=8#64 from rfl,
   show signExtend12 16#12=16#64 from rfl,show signExtend12 24#12=24#64 from rfl,
   show (1#64:Word).toNat % 64=1 from rfl,show (5#64:Word).toNat % 64=5 from rfl,
   hu12_pA,r12 .x2 (by dc),rs1 .x2 (by dc),r09 .x2 (by dc)]
  repeat (first
   | exact hsp136
   | exact hsp112
   | (rw [← BitVec.ofNat_add];exact ok_lo (by om) (by om))
   | exact ok_lo (by om) (by om)
   | (intro he;rw [← BitVec.ofNat_add] at he;exact hpA_ne_sp _ (by om) he.symm)
   | (intro he;have:=congrArg BitVec.toNat he
      try rw [← BitVec.ofNat_add] at this
      rw [BVN (by om),BVN (by om)] at this;om)
   | refine ⟨?_,?_⟩))
 set u14:=s54Rd6b.res.toState u12 with hu14
 have hret:=SafeSteps.of_ret codeAt_ms_read 30 rfl u14 rfl
 have r14b:RegsPreserved [.x1,.x6,.x7,.x8,.x9,.x24,.x25] u12 u14:=SymState.regsPreserved rfl u12 _
 have r14:RegsPreserved [.x1,.x5,.x6,.x7,.x8,.x9,.x24,.x25] u11 u14 :=
  r12.trans r14b (by dc) (by dc)
 have hu12_p0:u12.getMem (W64 (0x110000+32*(c / 2)))=W64 nP:=by
  rw [m12,h11_out _ (by om) (by om) (fun hp => by om)];exact hp_cnt
 have hu12_p8:u12.getMem (W64 (0x110000+32*(c / 2)+8))=W64 stP:=by
  rw [m12,h11_out _ (by om) (by om) (fun hp => by om)];exact hp_st
 have h14_mem:∀ a,u14.getMem a =
     if a=W64 (0x110000+32*(c / 2)+24) then W64 sibHd
     else if a=W64 (0x110000+32*(c / 2)+16) then W64 j
     else if a=W64 (0x110000+32*(c / 2)+8) then W64 (stP+1)
     else u11.getMem a:=by
  intro a
  simp only [hu14,Result.toState,SGM,s54Rd6b.res,memEval,Addr.eval,E.eval,
   BinOp.eval,BVZ,show signExtend12 112#12=112#64 from rfl,
   show signExtend12 8#12=8#64 from rfl,show signExtend12 16#12=16#64 from rfl,
   show signExtend12 24#12=24#64 from rfl,
   show (1#64:Word).toNat % 64=1 from rfl,show (5#64:Word).toNat % 64=5 from rfl,
   hu12_pA,r12 .x2 (by dc),rs1 .x2 (by dc),r09 .x2 (by dc),← BitVec.ofNat_add,
   hu12_t0,hu12_p8,m12,hsp_out 112 (by simp),(BitVec.ofNat_add stP 1).symm]
  rfl
 have hne_p:∀ o1 o2:Nat,o1 < 32 -> o2 < 32 -> o1 ≠ o2 ->
     W64 (0x110000+32*(c / 2)+o1) ≠ W64 (0x110000+32*(c / 2)+o2):=by
  intro o1 o2 h1' h2' hne he
  have:=congrArg BitVec.toNat he
  rw [BVN (by om),BVN (by om)] at this;om
 have u14_ra:u14.getReg .x1=s.getReg .x1:=by
  simp only [hu14,Result.toState,SGR,s54Rd6b.res,RegFile.get,E.eval,BinOp.eval,
   show signExtend12 136#12=136#64 from rfl,r12 .x2 (by dc),rs1 .x2 (by dc),r09 .x2 (by dc),m12]
  simpa using hsp_out 136 (by simp)
 have hrd0s:s54Rd0.res.steps ≤ 2:=by dc
 have hrd0c:s54Rd0.res.cycles ≤ 2:=by dc
 have hrd3s:s54Rd3.res.steps ≤ 2:=by dc
 have hrd3c:s54Rd3.res.cycles ≤ 3:=by dc
 have hrd6as:s54Rd6a.res.steps ≤ 5:=by dc
 have hrd6ac:s54Rd6a.res.cycles ≤ 8:=by dc
 have hrd6bs:s54Rd6b.res.steps ≤ 12:=by dc
 have hrd6bc:s54Rd6b.res.cycles ≤ 16:=by dc
 refine ⟨_,s54Rd0.res.steps+1+5+k4+s54Rd3.res.steps+1+klk+ks1+s54Rd6a.res.steps+s54Rd6b.res.steps+1,
  s54Rd0.res.cycles+1+8+k4+s54Rd3.res.cycles+1+clk+ks1+s54Rd6a.res.cycles+s54Rd6b.res.cycles+1,
  by om,by om,
  (((((((((h0.trans st_c1).trans st_b).trans st4).trans h3).trans st_c3).trans
   st_lk).trans st_s1).trans h6a).trans h6b).trans hret,
  by change u14.getReg .x1 &&& ~~~1#64=_;rw [u14_ra],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [MGR,hu14,Result.toState,SGR,s54Rd6b.res,
    RegFile.get,E.eval,BinOp.eval,show (1#64:Word).toNat % 64=1 from rfl,
    r12 .x8 (by dc),rs1 .x8 (by dc),r09 .x8 (by dc),hs0]
   apply BVE
   rw [BitVec.toNat_ushiftRight,BVN (by om),BVN (by om),
    Nat.shiftRight_eq_div_pow]
 · simp only [MGR,hu14,Result.toState,SGR,s54Rd6b.res,
    RegFile.get,E.eval,BinOp.eval,r12 .x9 (by dc),rs1 .x9 (by dc),r09 .x9 (by dc)]
   rw [BitVec.sub_eq_add_neg];rfl
 · simp only [MGR,hu14,Result.toState,SGR,s54Rd6b.res,
    RegFile.get,E.eval,BinOp.eval,show (1#64:Word).toNat % 64=1 from rfl,
    show (5#64:Word).toNat % 64=5 from rfl,hu12_pA]
 · simp only [MGR,hu14,Result.toState,SGR,s54Rd6b.res,
    RegFile.get,E.eval,BinOp.eval,show (1#64:Word).toNat % 64=1 from rfl,
    show (5#64:Word).toNat % 64=5 from rfl,hu12_pA,BVZ,hu12_p0]
 · rw [MGM,h14_mem,if_neg (hne_p 8 24 (by dc) (by dc) (by dc)),
    if_neg (hne_p 8 16 (by dc) (by dc) (by dc)),if_pos rfl]
 · rw [MGM,h14_mem,if_neg (hne_p 16 24 (by dc) (by dc) (by dc)),if_pos rfl]
 · rw [MGM,h14_mem,if_pos rfl]
 · rw [MGM,h14_mem]
   have hne_bA:∀ o,8 ≤ o -> o < 32 -> W64 (bktC+8*x) ≠ W64 (0x110000+32*(c / 2)+o):=by
    intro o ho1 ho2 he;have:=congrArg BitVec.toNat he
    rw [BVN (by om),BVN (by om)] at this;om
   rw [if_neg (hne_bA 24 (by dc) (by dc)),if_neg (hne_bA 16 (by dc) (by dc)),
    if_neg (hne_bA 8 (by dc) (by dc)),ms1]
   have hu9_bC':=u9_bC
   rw [← hx_def,htl_eq,u8_bC,BVN (by om)] at hu9_bC'
   rw [htl_eq_s,hmemB,BVN (by om)]
   simpa [NML (by om:hd < 2 ^ 32)] using hu9_bC'
 · intro hp
   rw [MGM,h14_mem,htl_eq_s]
   rw [htl_eq_s] at hp
   have htl_hi':=(htl_cur hp).1
   have hne_e:∀ o,8 ≤ o -> o < 32 ->
       W64 (eb+24*(tl - 1)+16) ≠ W64 (0x110000+32*(c / 2)+o):=by
    intro o ho1 ho2 he;have:=congrArg BitVec.toNat he
    rw [BVN (by om),BVN (by om)] at this;om
   rw [if_neg (hne_e 24 (by dc) (by dc)),if_neg (hne_e 16 (by dc) (by dc)),
    if_neg (hne_e 8 (by dc) (by dc)),ms1]
   have hu9_tl':=u9_tl (by rw [← hx_def,htl_eq];exact hp)
   rw [← hx_def,htl_eq] at hu9_tl'
   rw [hu9_tl',m08,m0,if_neg (hne_sp_lo _ (by om)).1,if_neg (hne_sp_lo _ (by om)).2]
 · intro r hr
   by_cases h1r:r=.x1
   · subst h1r;rw [MGR,u14_ra]
   · have r14':r ∉ [Reg.x1,.x5,.x6,.x7,.x8,.x9,.x24,.x25]:=by
      intro h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1r rfl
      all_goals exact absurd (by decide:_ ∈ _) hr
     have r09':r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x13,.x14,.x15,.x28,.x29,.x30,.x31]:=by
      intro h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1r rfl
      all_goals exact absurd (by decide:_ ∈ _) hr
     rw [MGR,r14 r r14',rs1.mono (by dc) r hr,r09 r r09']
 · intro a ha
   have ha_sp:=ha ((s.getReg .x2).toNat+112,(s.getReg .x2).toNat+144) (by simp)
   have ha_pA:=ha (0x110000+32*(c / 2)+8,0x110000+32*(c / 2)+32) (by simp)
   have ha_bA:=ha (bktC+8*x,bktC+8*x+8) (by simp)
   dsimp only at ha_sp ha_pA ha_bA
   rw [MGM,h14_mem,
    if_neg (by rintro rfl;rw [BVN (by om)] at ha_pA;om),
    if_neg (by rintro rfl;rw [BVN (by om)] at ha_pA;om),
    if_neg (by rintro rfl;rw [BVN (by om)] at ha_pA;om),
    ms1,mlk a (fun r hr => by
     rw [htl_eq] at hr
     simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
     rcases hr with rfl | hr
     · exact ha_bA
     · split at hr
       · next hp =>
         simp only [List.mem_singleton] at hr;subst hr
         exact ha (eb+24*(tl - 1)+16,eb+24*(tl - 1)+24) (by
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,htl_eq_s,hp,
           ↓reduceIte,or_true])
       · simp at hr),
    m08,m0,
    if_neg (by rintro rfl;rw [BVA] at ha_sp;simp only [BVO] at ha_sp;om),
    if_neg (by rintro rfl;rw [BVA] at ha_sp;simp only [BVO] at ha_sp;om)]
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
