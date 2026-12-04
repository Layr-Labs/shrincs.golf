import ShrincsGolfCandidate.Bgs4.CompactWire
import ShrincsGolfCandidate.Bgs4.Scan.Codec
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire Machine.Images Machine.Rv Machine.Base Machine.TablesAndCtrs

/-- S=2996 packer (`fn_225c`): writes the 13-byte suffix `ScanWire.tail` of the FTS counter and
    the four HT bases `ctr/4`; bytes below the suffix are untouched. -/
abbrev Pack := ∀ (f a b c d : Nat), f<2^26 → a<2^23 → b<2^23 → c<2^24 → d<2^24 →
    ∀ (s : MachineState), s.pc=0x225c →
    s.getMem ADDR_CTRS=BitVec.ofNat 64 f →
    s.getMem (ADDR_CTRS+8#64)=BitVec.ofNat 64 a →
    s.getMem (ADDR_CTRS+16#64)=BitVec.ofNat 64 b →
    s.getMem (ADDR_CTRS+24#64)=BitVec.ofNat 64 c →
    s.getMem (ADDR_CTRS+32#64)=BitVec.ofNat 64 d →
    ∃ t, Steps signImage s 76 100 t ∧ t.pc=0x13c8 ∧
      (∀ j<13, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR+j))=
        (ScanWire.tail f (a/4) (b/4) (c/4) (d/4)).extractLsb' (8*j) 8) ∧
      (∀ u : Word, u.toNat<LAYOUT_SIG+OFF_CTR → t.getByte u=s.getByte u)

/-- S=2996 unpacker (`fn_1e30`): reads the 13-byte suffix and writes the FTS counter and the four
    HT *bases* to `ADDR_CTRS`; the HT header later forms `base <<< 26 = (4*base) <<< 24`. -/
abbrev Unpack := ∀ (v : BitVec 104) (s : MachineState), s.pc=0x1e30 →
    (∀ j<13, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR+j))=v.extractLsb' (8*j) 8) →
    ∃ t, Steps verifyImage s 315 315 t ∧ t.pc=0x100c ∧ t.getReg .x2=s.getReg .x2 ∧
      t.getMem ADDR_CTRS=BitVec.ofNat 64 (ScanWire.decoded v).1 ∧
      t.getMem (ADDR_CTRS+8#64)=BitVec.ofNat 64 (ScanWire.decoded v).2.1 ∧
      t.getMem (ADDR_CTRS+16#64)=BitVec.ofNat 64 (ScanWire.decoded v).2.2.1 ∧
      t.getMem (ADDR_CTRS+24#64)=BitVec.ofNat 64 (ScanWire.decoded v).2.2.2.1 ∧
      t.getMem (ADDR_CTRS+32#64)=BitVec.ofNat 64 (ScanWire.decoded v).2.2.2.2 ∧
      MemEqOutside unpackCtrsMem s t

end ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
