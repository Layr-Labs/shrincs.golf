import ShrincsGolfCandidate.Bgs4.Machine.WidthEmitFrame
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyInterface
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base TablesAndCtrs Wire Scheme Codebook

structure HtInputs (sig : WidthWire.Short) (pk : PublicKey) (flags : List Bool) (s : MachineState) : Prop where
  rankValid : WidthCounter.rankField (WidthWire.short sig).2.2 < 1820
  key : ∀ i<2, s.getMem (BitVec.ofNat 64 (32+8*i))=pk.extractLsb' (64*i) 64
  lows : ∀ j : Fin TOTAL_NODES, ∀ i<2,
    s.getMem (BitVec.ofNat 64 (96+16*j.val+8*i)) =
      (WidthWire.short sig).1.extractLsb' (128+128*j.val+64*i) 64
  ht : HtParamsTableAt s
  ctrs : ∀ j : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (4944+8*(j.val+1))) =
    BitVec.ofNat 64 ((WidthPublic.parsed [] sig).ctrsHt j).toNat
  packed : WidthEmit.Packed s.getMem (WidthWire.short sig).2.1
  cursor : (WidthEmit.cursor s).toNat=WidthBits.lanes flags
  highs : WidthEmit.Highs s.getMem flags (WidthWire.short sig).2.1

def htCheck (sig : WidthWire.Short) (pk : PublicKey) (gd : GoodDigest) (rt : Node) :=
  (do
    let r ← WidthPublic.scanHt sig D_LAYERS gd.pos.toNat rt (WidthFlags.forest gd)
    pure (do
      let (top,fs) ← r
      let _ ← WidthWire.unpack fs sig
      if nodeLo top=pk then some () else none) : OracleComp HashSpec (Option Unit))

def HtRun : Prop :=
  ∀ (sig : WidthWire.Short) (pk : PublicKey) (gd : GoodDigest) (rt : Node) (s : MachineState),
    s.pc=0x13f8#64 → s.getReg .x2=BitVec.ofNat 64 MEMORY_BYTES →
    s.getReg .x4=BitVec.ofNat 64 gd.pos.toNat →
    s.getReg .x23=nodeLo0 rt → s.getReg .x24=nodeLo1 rt →
    s.getReg .x25=BitVec.ofNat 64 (nodeHiBit rt) →
    HtInputs sig pk (WidthFlags.forest gd) s →
    SimRun WidthImages.verifyImage s (htCheck sig pk gd rt) 185000
      (fun t v c => fetch WidthImages.verifyImage t=some (.base .ECALL) ∧
        t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=v ∧ c.cycles≤500000)

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyInterface
