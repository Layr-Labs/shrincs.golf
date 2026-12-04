import ShrincsGolfCandidate.Bgs4.Machine.CompactPlace
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignImage
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignBits
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignMath
import ShrincsGolfCandidate.Bgs4.Machine.CompactContracts

namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv CompactBlocks

theorem packCtrs_spec : CompactContracts.Pack := by
  intro f a b c d bf ba bb bc bd s pc hf ha hb hc hd
  change s.getMem 4944 = _ at hf
  change s.getMem 4952 = _ at ha
  change s.getMem 4960 = _ at hb
  change s.getMem 4968 = _ at hc
  change s.getMem 4976 = _ at hd
  let r := CompactColex.rank (CompactColex.bars (CompactWire.high a b c d))
  let lo := CompactSign.low (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)
  let hi := CompactSign.high (BitVec.ofNat 64 c) (BitVec.ofNat 64 d) (BitVec.ofNat 64 r)
  have m : ∀ u, (sg.res.toState s).getMem u=CompactSign.placed s lo hi u := by
    intro u
    rw [CompactSign.write_words]
    rw [hf,ha,hb,hc,hd,CompactSign.rank_eq a b c d ba bb bc bd]
    rfl
  obtain ⟨bytes,preserved⟩ := CompactSign.placed_spec s _ lo hi m
  have tailEq : (hi ++ lo).extractLsb' 0 104=ScanWire.tail f (a/4) (b/4) (c/4) (d/4) :=
    CompactSign.merged f a b c d r rfl
  exact ⟨_,CompactSign.run s pc,CompactSign.end_pc s,fun j hj => (bytes j hj).trans
    (congrArg (fun x : BitVec 104 => x.extractLsb' (8*j) 8) tailEq),preserved⟩
end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactCodec.packCtrs_spec
