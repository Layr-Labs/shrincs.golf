import ShrincsGolfCandidate.Bgs4.Machine.WidthSignStart
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignHtState
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestContract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private hmsgLoopClob hmsgLoopMem from ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig

def limit := 12000000000
structure End (skSeed r : BitVec 128) (ctr : Nat) (gd : GoodDigest)
    (t : MachineState) (x : Node × List Node) : Prop where
  pc : t.pc=SG_PC_sign_ht_loop
  sp : t.getReg .x2=SP_INIT
  layer : t.getReg .x3=0#64
  pos : t.getReg .x4=BitVec.ofNat 64 gd.pos.toNat
  root0 : t.getReg .x23=nodeLo0 x.1
  root1 : t.getReg .x24=nodeLo1 x.1
  root2 : t.getReg .x25=BitVec.ofNat 64 (nodeHiBit x.1)
  ht : HtParamsTableAt t
  stored : SigPrefixInv skSeed r (htSigBase 0) x.2 t
  counters : CtrTableInv ctr 0 [] t
  flags : WidthRoute.SignFlags (WidthFlags.forest gd) t

def Contract : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (raw : BitVec 256) (s0 : MachineState),
    WidthSignStart.Ready sk msg raw s0 →
    ∀ (s : MachineState) (gd : GoodDigest) (ans : BitVec 256) (ctr : Nat),
      decodeHMsg ans=some gd → ctr<M_FTS → s.pc=SG_PC_sign_hmsg_ok →
      s.getReg .x8=BitVec.ofNat 64 ctr →
      (∀ k<4,s.getMem (ADDR_DIG+BitVec.ofNat 64 (8*k))=ans.extractLsb' (64*k) 64) →
      RegsPreserved hmsgLoopClob s0 s → MemEqOutside hmsgLoopMem s0 s →
      SimRun WidthImages.signImage s (WidthProjected.run (bgsSignFtsM (skSeedOf sk) gd)) limit
        (fun t x cost => End (skSeedOf sk) (raw.extractLsb' 0 128) ctr gd t x ∧ cost.cycles≤limit)
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestContract
