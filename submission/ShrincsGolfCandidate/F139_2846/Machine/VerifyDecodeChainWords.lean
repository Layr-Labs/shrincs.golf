import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodeWords
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeWire

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainWords

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_ofNat_zext8)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open private load64 load8 low high extraBit from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert
open private fromChain chunks120 from ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

theorem load64_eval (s : MachineState) (p : Word) :
    (load64 p).eval s = VerifyDecodeWire.unaligned s p := by
  let sh := 8 * byteOffset p
  have hs : sh < 64 := by have h := byteOffset_lt_8 p; omega
  by_cases hz : sh = 0
  · simp only [load64, VerifyDecodeWire.unaligned, show 8 * byteOffset p = 0 from hz, if_true, E.eval]
  · have ho : (word sh).toNat % 64 = sh := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hs]
    have hn : (-word sh).toNat % 64 = 64 - sh := by
      rw [BitVec.toNat_neg, bv_ofNat_toNat_of_lt (by omega)]
      omega
    change E.eval s (if sh = 0 then _ else _) = _
    rw [if_neg hz]
    change (s.getMem (alignToDword p + 8#64) <<< ((-word sh).toNat % 64)) |||
      (s.getMem (alignToDword p) >>> ((word sh).toNat % 64)) = _
    rw [hn, ho]
    unfold VerifyDecodeWire.unaligned
    rw [if_neg hz]
    exact BitVec.or_comm _ _

theorem load8_eval (s : MachineState) (p : Word) :
    (load8 p).eval s = (s.getByte p).zeroExtend 64 := rfl

private theorem bit_word (byte : Byte) (j : Nat) (hj : j < 8) :
    (byte.zeroExtend 64 >>> j) &&& 1#64 = (byte.extractLsb' j 1).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = 0
  · subst i
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hj, show j < 64 by omega]
  · have hm : (1#64 : Word).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show 1 < 2 ^ i by exact Nat.one_lt_pow (by omega) (by decide))]
    simp [BitVec.getLsbD_and, hm, BitVec.getLsbD_setWidth, show ¬ i < 1 by omega]

/-- Identify the words stored by one chain iteration with the codec's
    chain node for that wire index. -/
theorem stored (s t : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (i : Fin 136) (h : Unpacked s t i) (hl : Loaded s msg pk raw)
    (hd : s.getByte (addr i.val) = BitVec.ofNat 8 (tail raw / 139 ^ i.val % 139))
    (hv : (WireCodec.decodeSig raw).validTail = true) :
    SlotAt t (WireSlots.chainAddr i) ((sigParts (WireCodec.decodeSig raw)).chains i) := by
  have hi := i.isLt
  have hSig : SIG_BYTES = 2846 := rfl
  have hLo := VerifyDecodeWire.read s msg pk raw hl (15 * i.val) (by omega)
  have hHi := VerifyDecodeWire.read s msg pk raw hl (15 * i.val + 8) (by omega)
  have hp0 : input i.val = VerifyDecodeWire.wireBase + word (15 * i.val) := (bv_ofNat_add 80 _).symm
  have hp1 : input i.val + 8#64 = VerifyDecodeWire.wireBase + word (15 * i.val + 8) := by
    rw [hp0, BitVec.add_assoc, bv_ofNat_add (15 * i.val) 8]
  have hWireLo : (low i).eval s = raw.extractLsb' (120 * i.val) 64 := by
    rw [low, load64_eval, hp0, hLo, show 8 * (15 * i.val) = 120 * i.val by omega]
  let d := VerifyDecodeCodec.digit raw ⟨i.val, by omega⟩
  have hD : (load8 (addr i.val)).eval s = word d.val := by
    rw [load8_eval, hd]
    exact bv_ofNat_zext8 _ ((Nat.mod_lt _ (by decide : 0 < 139)).trans (by decide))
  have hWireHi : (high i).eval s =
      (raw.extractLsb' (120 * i.val + 64) 64 &&& 0x00ffffffffffffff#64) ||| (word d.val <<< (56 : Nat)) := by
    simp only [high, E.eval, BinOp.eval, hD]
    rw [load64_eval, hp1, hHi, show 8 * (15 * i.val + 8) = 120 * i.val + 64 by omega]
    exact BitVec.or_comm _ _
  let bit := raw.extractLsb' (20760 + i.val) 1
  have hBa : bitAddr i.val = VerifyDecodeWire.wireBase + word (2595 + i.val / 8) := by
    rw [bv_ofNat_add]
    unfold bitAddr
    congr 1
    omega
  have hBb := hl.signature (2595 + i.val / 8) (by omega)
  have hWireBit : (extraBit i).eval s = word bit.toNat := by
    have hu : (word (i.val % 8)).toNat % 64 = i.val % 8 := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [extraBit, E.eval, BinOp.eval, load8_eval, hBa, hBb, hu]
    rw [bit_word _ _ (by omega), VerifyDecodeNodeWords.extract_extract _ _ _ _ _ (by omega)]
    have he : 8 * (2595 + i.val / 8) + i.val % 8 = 20760 + i.val := by omega
    rw [he]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, bit]
  obtain ⟨hr, hq⟩ := (VerifyDecodeCodec.valid raw).mp hv
  have hParts := VerifyDecodeCodec.parts_eq raw hr hq
  have he : (sigParts (WireCodec.decodeSig raw)).chains i = fromChain (raw.extractLsb' (120 * i.val) 120) bit d := by
    rw [hParts]
    change fromChain ((raw.extractLsb' 0 16320).extractLsb' (120 * i.val) 120)
      ((raw.extractLsb' 20760 136).extractLsb' i.val 1) d = _
    rw [VerifyDecodeNodeWords.extract_extract _ _ _ _ _ (by omega),
      VerifyDecodeNodeWords.extract_extract _ _ _ _ _ (by omega)]
    simp only [Nat.zero_add, bit]
  obtain ⟨ha, hb, hc⟩ := VerifyDecodeNodeWords.chain raw (120 * i.val) bit d
  rw [he]
  refine ⟨h.1.trans (hWireLo.trans ha.symm), h.2.1.trans (hWireHi.trans hb.symm),
    h.2.2.trans (hWireBit.trans (congrArg word hc.symm))⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainWords
