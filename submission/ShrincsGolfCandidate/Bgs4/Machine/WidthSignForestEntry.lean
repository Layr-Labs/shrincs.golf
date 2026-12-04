import ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFlags

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof CodebookHelpers
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

private def saveCode := (signTopCode.drop 51).take 3
private def setupCode := (signTopCode.drop 55).take 14
shrincs_block save := symRun {} saveCode 0x1000#64 3
shrincs_block setup := symRun {} setupCode 0x1000#64 14
private theorem hmsg_pos_extract (ans : BitVec 256) :
    (ans.extractLsb' 0 64 >>> 27) = BitVec.ofNat 64 (extractPos ans).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    extractPos, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h37 : i < 37
  · have hlt : 27 + i < 64 := by omega
    have htb : (ans.extractLsb' 27 37).toNat.testBit i = (ans.extractLsb' 27 37).getLsbD i := rfl
    rw [htb, BitVec.getLsbD_extractLsb']; simp [h37, hlt]
  · have hlt : (ans.extractLsb' 27 37).toNat < 2 ^ i :=
      lt_of_lt_of_le (ans.extractLsb' 27 37).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; simp [show ¬ (27 + i < 64) by omega]


def changed := [(.x1 : Reg),.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x18,.x20,.x21,.x27,.x28,.x29,.x30,.x31]
local instance : NeZero BGS_R := ⟨by decide⟩

def written : List (Nat × Nat) := [(0x1330,0x1340),(0x1350,0x1358)]

structure Ready (ctr : Nat) (ans : BitVec 256) (s t : MachineState) : Prop where
  pc : t.pc=0x1114#64
  owner : t.getReg .x8=7#64
  cursor : t.getReg .x20=0#64
  next : t.getReg .x21=0x2000#64
  cur : t.getReg .x18=0#64
  pos : t.getReg .x4=BitVec.ofNat 64 (extractPos ans).toNat
  leaves : t.getReg .x27=hMsgW1 ans
  ranks : ∀ i : Fin BGS_R, (t.getHalfword (ADDR_RANKS+BitVec.ofNat 64 (2*i.val))).toNat=(extractRank ans i).val
  first : t.getReg .x10=BitVec.ofNat 64 (extractRank ans 7).val
  counter : t.getMem ADDR_CTRS=BitVec.ofNat 64 ctr
  regs : RegsPreserved changed s t
  mem : MemEqOutside written s t

theorem enter (ctr : Nat) (ans : BitVec 256) (s : MachineState) (pc : s.pc=SG_PC_sign_hmsg_ok)
    (fc : s.getReg .x8=BitVec.ofNat 64 ctr)
    (dig : ∀ k<4,s.getMem (ADDR_DIG+BitVec.ofNat 64 (8*k))=ans.extractLsb' (64*k) 64) :
    ∃ t,Steps WidthImages.signImage s 106 160 t ∧ Ready ctr ans s t := by
  have scode : CodeAt WidthImages.signImage SG_PC_sign_hmsg_ok saveCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have tcode : CodeAt WidthImages.signImage 0x10dc#64 setupCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have S := symRun_reloc save (by decide) scode s pc trivial
  let u := save.res.st.toState s (save.res.pc.eval s+(SG_PC_sign_hmsg_ok-0x1000#64))
  have up : u.pc=0x10d8#64 := rfl
  have um (a : Word) (ne : a≠ADDR_CTRS) : u.getMem a=s.getMem a := by
    simp only [u,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,show (0x1350#64 : Word)=ADDR_CTRS from rfl,ne,if_false]
  have uc : u.getMem ADDR_CTRS=BitVec.ofNat 64 ctr := by
    simp only [u,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,show (0x1350#64 : Word)=ADDR_CTRS from rfl,if_true,fc]
  have jcode : CodeAt WidthImages.signImage 0x10d8#64 [0x77c000ef#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,J,vp,vra,vr,vm⟩ := WidthForestCall.jump (target:=SG_PC_bgs_extract_ranks) jcode 0x77c#21 rfl rfl u up
  have code : CodeAt WidthImages.signImage SG_PC_bgs_extract_ranks bgsExtractRanksCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,Z,zp,zranks,zregs,zm⟩ := bgsExtractRanks_spec code ans v vp
    ((vm _).trans ((um _ (by decide)).trans (dig 2 (by decide)))) ((vm _).trans ((um _ (by decide)).trans (dig 3 (by decide))))
  rw [vra] at zp
  have zp' : z.pc=0x10dc#64 := zp
  have T := symRun_reloc setup (by decide) tcode z zp' (by simp only [Result.obligs, setup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
  let t := setup.res.st.toState z (setup.res.pc.eval z+(0x10dc#64-0x1000#64))
  have tm (a : Word) : t.getMem a=z.getMem a := SymState.memEq_of_nil rfl z _ _
  have keep (a : Word) (h : a.toNat<0x1330 ∨ 0x1340≤a.toNat) : z.getMem a=v.getMem a :=
    zm a (by intro k hk;simp only [bgsExtractRanksMem,List.mem_singleton] at hk;subst k;exact h)
  have zlo : z.getMem 0x1240#64=ans.extractLsb' 0 64 := (keep _ (by decide)).trans ((vm _).trans ((um _ (by decide)).trans (dig 0 (by decide))))
  have zhi : z.getMem 0x1248#64=hMsgW1 ans := (keep _ (by decide)).trans ((vm _).trans ((um _ (by decide)).trans (dig 1 (by decide))))
  have first := zranks (7:Fin BGS_R)
  have load : t.getReg .x10=(z.getHalfword 0x133e#64).zeroExtend 64 := by rfl
  refine ⟨t,((S.trans J).trans Z).trans T,⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change z.getMem 0x1240#64 >>> 27 = _
    rw [zlo];exact hmsg_pos_extract ans
  · exact zhi
  · intro i;simpa only [MachineState.getHalfword,tm] using zranks i
  · rw [load];apply BitVec.eq_of_toNat_eq
    have small := (extractRank ans 7).isLt
    change (z.getHalfword 0x133e#64).toNat=(extractRank ans 7).val at first
    change ((z.getHalfword 0x133e#64).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,first]
  · rw [tm,keep _ (by decide),vm,uc]
  · have ar : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
    have tr : RegsPreserved [.x4,.x5,.x6,.x8,.x10,.x18,.x20,.x21,.x27] z t := SymState.regsPreserved (by decide) z _
    exact ((ar.trans (c:=changed) vr (by decide) (by decide)).trans (c:=changed) zregs (by simp) (by decide)).trans tr (by simp) (by decide)
  · intro a ex
    have ra := ex (0x1330,0x1340) (by decide)
    have ca := ex (0x1350,0x1358) (by decide)
    have ne : a≠ADDR_CTRS := by rintro rfl;exact (by decide : ¬((ADDR_CTRS).toNat<0x1350 ∨ 0x1358≤ADDR_CTRS.toNat)) ca
    rw [tm,keep _ ra,vm,um _ ne]

private def beforeCode := (signTopCode.drop 55).take 9
shrincs_block before := symRun {} beforeCode 0x1000#64 9

structure LoopReady (ctr : Nat) (ans : BitVec 256) (s t : MachineState) : Prop where
  pc : t.pc=0x1100#64
  owner : t.getReg .x8=7#64
  cursor : t.getReg .x20=0#64
  next : t.getReg .x21=0x2000#64
  cur : t.getReg .x18=0#64
  pos : t.getReg .x4=BitVec.ofNat 64 (extractPos ans).toNat
  leaves : t.getReg .x27=hMsgW1 ans
  ranks : ∀ i : Fin BGS_R, (t.getHalfword (ADDR_RANKS+BitVec.ofNat 64 (2*i.val))).toNat=(extractRank ans i).val
  counter : t.getMem ADDR_CTRS=BitVec.ofNat 64 ctr
  regs : RegsPreserved changed s t
  mem : MemEqOutside written s t

theorem before_loop (ctr : Nat) (ans : BitVec 256) (s : MachineState) (pc : s.pc=SG_PC_sign_hmsg_ok)
    (fc : s.getReg .x8=BitVec.ofNat 64 ctr)
    (dig : ∀ k<4,s.getMem (ADDR_DIG+BitVec.ofNat 64 (8*k))=ans.extractLsb' (64*k) 64) :
    ∃ t,Steps WidthImages.signImage s 101 155 t ∧ LoopReady ctr ans s t := by
  have scode : CodeAt WidthImages.signImage SG_PC_sign_hmsg_ok saveCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have tcode : CodeAt WidthImages.signImage 0x10dc#64 beforeCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have S := symRun_reloc save (by decide) scode s pc trivial
  let u := save.res.st.toState s (save.res.pc.eval s+(SG_PC_sign_hmsg_ok-0x1000#64))
  have up : u.pc=0x10d8#64 := rfl
  have um (a : Word) (ne : a≠ADDR_CTRS) : u.getMem a=s.getMem a := by
    simp only [u,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,show (0x1350#64 : Word)=ADDR_CTRS from rfl,ne,if_false]
  have uc : u.getMem ADDR_CTRS=BitVec.ofNat 64 ctr := by
    simp only [u,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,show (0x1350#64 : Word)=ADDR_CTRS from rfl,if_true,fc]
  have jcode : CodeAt WidthImages.signImage 0x10d8#64 [0x77c000ef#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,J,vp,vra,vr,vm⟩ := WidthForestCall.jump (target:=SG_PC_bgs_extract_ranks) jcode 0x77c#21 rfl rfl u up
  have code : CodeAt WidthImages.signImage SG_PC_bgs_extract_ranks bgsExtractRanksCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,Z,zp,zranks,zregs,zm⟩ := bgsExtractRanks_spec code ans v vp
    ((vm _).trans ((um _ (by decide)).trans (dig 2 (by decide)))) ((vm _).trans ((um _ (by decide)).trans (dig 3 (by decide))))
  rw [vra] at zp
  have zp' : z.pc=0x10dc#64 := zp
  have T := symRun_reloc before (by decide) tcode z zp' (by simp only [Result.obligs, before.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
  let t := before.res.st.toState z (before.res.pc.eval z+(0x10dc#64-0x1000#64))
  have tm (a : Word) : t.getMem a=z.getMem a := SymState.memEq_of_nil rfl z _ _
  have keep (a : Word) (h : a.toNat<0x1330 ∨ 0x1340≤a.toNat) : z.getMem a=v.getMem a :=
    zm a (by intro k hk;simp only [bgsExtractRanksMem,List.mem_singleton] at hk;subst k;exact h)
  have zlo : z.getMem 0x1240#64=ans.extractLsb' 0 64 := (keep _ (by decide)).trans ((vm _).trans ((um _ (by decide)).trans (dig 0 (by decide))))
  have zhi : z.getMem 0x1248#64=hMsgW1 ans := (keep _ (by decide)).trans ((vm _).trans ((um _ (by decide)).trans (dig 1 (by decide))))
  refine ⟨t,((S.trans J).trans Z).trans T,⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · change z.getMem 0x1240#64 >>> 27 = _
    rw [zlo];exact hmsg_pos_extract ans
  · exact zhi
  · intro i;simpa only [MachineState.getHalfword,tm] using zranks i
  · rw [tm,keep _ (by decide),vm,uc]
  · have ar : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
    have tr : RegsPreserved [.x4,.x5,.x6,.x8,.x10,.x18,.x20,.x21,.x27] z t := SymState.regsPreserved (by decide) z _
    exact ((ar.trans (c:=changed) vr (by decide) (by decide)).trans (c:=changed) zregs (by simp) (by decide)).trans tr (by simp) (by decide)
  · intro a ex
    have ra := ex (0x1330,0x1340) (by decide)
    have ca := ex (0x1350,0x1358) (by decide)
    have ne : a≠ADDR_CTRS := by rintro rfl;exact (by decide : ¬((ADDR_CTRS).toNat<0x1350 ∨ 0x1358≤ADDR_CTRS.toNat)) ca
    rw [tm,keep _ ra,vm,um _ ne]

#print axioms before_loop
#print axioms enter
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEntry
