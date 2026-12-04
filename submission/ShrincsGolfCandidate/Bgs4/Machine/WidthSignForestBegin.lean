import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestContract
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEntry
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestLayers
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof CodebookHelpers
open private SigPrefixInv.of_lowMemEq LowMemEq.of_memEqOutside RanksTableAt bgsNextPtr bgsCurPtr from ShrincsGolfCandidate.Bgs4.Machine.SignProof
open private hmsgLoopClob hmsgLoopMem from ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
open private htParams_of_memEqOutside ccap_of_memEqOutside dp_of_memEqOutside from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

structure Begin (skSeed r : BitVec 128) (ctr : Nat) (gd : GoodDigest) (ans : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc=SG_PC_sign_bgs_layer
  sp : t.getReg .x2=SP_INIT
  pos : t.getReg .x4=BitVec.ofNat 64 gd.pos.toNat
  row : t.getReg .x8=7#64
  next : t.getReg .x18=bgsNextPtr 7
  base : t.getReg .x20=BitVec.ofNat 64 (bgsLayerSigBase 7)
  cur : t.getReg .x21=bgsCurPtr 7
  leaves : t.getReg .x27=hMsgW1 ans
  ccap : CCapTableAt t
  dp : BgsDpTableAt t
  ranks : RanksTableAt ans t
  stored : SigPrefixInv skSeed r 0 [] t
  counters : CtrTableInv ctr 0 [] t
  ht : HtParamsTableAt t
  flags : WidthRoute.SignFlags (WidthForestPrefix.prior gd 7) t

theorem enter (sk : SecretKey) (msg : Message) (raw : BitVec 256) (s0 : MachineState)
    (ready : WidthSignStart.Ready sk msg raw s0) (s : MachineState) (gd : GoodDigest) (ans : BitVec 256) (ctr : Nat)
    (decoded : decodeHMsg ans=some gd) (_ : ctr<M_FTS) (pc : s.pc=SG_PC_sign_hmsg_ok)
    (fc : s.getReg .x8=BitVec.ofNat 64 ctr) (dig : ∀ k<4,s.getMem (ADDR_DIG+BitVec.ofNat 64 (8*k))=ans.extractLsb' (64*k) 64)
    (regs : RegsPreserved hmsgLoopClob s0 s) (mem : MemEqOutside hmsgLoopMem s0 s) :
    ∃ t, Steps WidthImages.signImage s 101 155 t ∧ Begin (skSeedOf sk) (raw.extractLsb' 0 128) ctr gd ans t := by
  obtain ⟨t,st,done⟩:=WidthSignForestEntry.before_loop ctr ans s pc fc dig
  let ranges := hmsgLoopMem ++ WidthSignForestEntry.written
  have hm : MemEqOutside ranges s0 t := fun a ha=>
    (done.mem a (fun r hr=>ha r (List.mem_append_right _ hr))).trans
      (mem a (fun r hr=>ha r (List.mem_append_left _ hr)))
  have al : ∀ r∈ranges,r.1%8=0 ∧ r.2%8=0 := by decide
  have p : gd.pos=extractPos ans := by
    unfold decodeHMsg at decoded;split_ifs at decoded;injection decoded with h;rw [←h]
  refine ⟨t,st,⟨done.pc, (done.regs _ (by decide)).trans ((regs _ (by decide)).trans ready.sp),
    by rw [p];exact done.pos,done.owner,done.cur,done.cursor,done.next,done.leaves,
    ccap_of_memEqOutside ready.ccap hm al (by decide),dp_of_memEqOutside ready.dp hm al (by decide),done.ranks,
    SigPrefixInv.of_lowMemEq ready.stored (LowMemEq.of_memEqOutside hm (by decide)),⟨done.counter,rfl,?_⟩,
    htParams_of_memEqOutside ready.ht hm (by decide),?_⟩⟩
  · intro _ impossible;nomatch impossible
  · intro j hj;change j<0 at hj;omega
#print axioms enter
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestBegin
