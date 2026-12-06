import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodeWords
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeWire

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSaltSlot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix

set_option maxRecDepth 8000

private def frameState : SymState :=
  let regs := RegFile.init.set .x10 (.c 0x3000#64)
  { SymState.init with regs := regs.set .x18 (.c 0xa60#64) }

shrincs_block unpack := symRunAux {} verify_block_19e0 0x19e0#64 18 frameState

private theorem lowHalf (a b : Word) :
    (b <<< (32 : Nat)) ||| (extractWord32 a 1).zeroExtend 64 =
      (a >>> (32 : Nat)) ||| (b <<< (32 : Nat)) := by
  rw [BitVec.or_comm (a >>> (32 : Nat))]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · simp [extractWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, h, hi, Nat.add_comm]
  · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, extractWord32, h,
      BitVec.getLsbD_of_ge a (32 + i) (by omega)]

private theorem wireSaltBit (raw : Bytes SIG_BYTES) :
    (VerifyDecodeCodec.saltBit raw).val = tail raw / 139 ^ 173 % 2 := by
  change popDigit (tail raw) 44 = _
  unfold popDigit
  change tail raw / (popRadices.take 44).prod % 2 = _
  rw [show (popRadices.take 44).prod = 139 ^ 173 by decide]

abbrev ranges : List (Nat × Nat) := [(0x2cc0, 0x2cd8)]
abbrev clobbers : List Reg := [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x18]

/-- Unpack the salt into its dedicated chain slot and set the decoder's
    successful return code. -/
theorem run (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hpc : s.pc = 0x19e0#64) (h10 : s.getReg .x10 = 0x3000#64)
    (h11 : s.getReg .x11 = 0x00ffffffffffffff#64) (h18 : s.getReg .x18 = 0xa60#64)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (tail raw / 139 ^ 172 % 139))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (tail raw / 139 ^ 173 % 2))
    (hl : Loaded s msg pk raw) (hv : (WireCodec.decodeSig raw).validTail = true) :
    let salt := (sigParts (WireCodec.decodeSig raw)).salt
    ∃ t, Steps verifyImage s 17 17 t ∧ t.pc = 0x1a24#64 ∧ t.getReg .x10 = 1#64 ∧
      t.getMem WireSlots.saltAddr = saltLo salt ∧ t.getMem (WireSlots.saltAddr + 8#64) = saltHi salt ∧
      t.getMem (WireSlots.saltAddr + 16#64) = BitVec.ofNat 64 (saltTop1 salt) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside ranges s t := by
  let t := unpack.res.toState s
  have hStart : frameState.toState s 0x19e0#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h10.symm | exact h18.symm
  have ho : ∀ o ∈ unpack.res.st.obl, o.holds s := by simp [unpack.res]
  have hst := (symRunAux_sound {} verifyImage s verify_block_19e0 0x19e0#64 18 frameState
    unpack.res unpack codeAt_verify_block_19e0 ho).1
  rw [hStart] at hst
  obtain ⟨hr, hq⟩ := (VerifyDecodeCodec.valid raw).mp hv
  have hp := VerifyDecodeCodec.parts_eq raw hr hq
  have hwLo := VerifyDecodeWire.read s msg pk raw hl 2580 (by decide)
  have hwHi := VerifyDecodeWire.read s msg pk raw hl 2588 (by decide)
  have hLo : t.getMem WireSlots.saltAddr = raw.extractLsb' 20640 64 := by
    change (s.getMem 2664#64 <<< (32 : Nat)) ||| (extractWord32 (s.getMem 2656#64) 1).zeroExtend 64 = _
    rw [lowHalf]
    exact hwLo
  let bit : BitVec 1 := BitVec.ofFin (VerifyDecodeCodec.saltBit raw)
  let d := VerifyDecodeCodec.digit raw 172
  have hHi : t.getMem (WireSlots.saltAddr + 8#64) =
      (raw.extractLsb' 20704 64 &&& 0x00ffffffffffffff#64) ||| (BitVec.ofNat 64 d.val <<< (56 : Nat)) := by
    have hu : (s.getMem 2672#64 <<< (32 : Nat)) ||| (s.getMem 2664#64 >>> (32 : Nat)) = raw.extractLsb' 20704 64 := by
      exact (BitVec.or_comm _ _).trans hwHi
    change (((s.getMem 2672#64 <<< (32 : Nat)) ||| (s.getMem 2664#64 >>> (32 : Nat))) &&&
      s.getReg .x11) ||| (s.getReg .x8 <<< (56 : Nat)) = _
    rw [hu, h11, h8]
    rfl
  have hBit : t.getMem (WireSlots.saltAddr + 16#64) = BitVec.ofNat 64 bit.toNat := by
    have hn : bit.toNat = tail raw / 139 ^ 173 % 2 := wireSaltBit raw
    change (s.getReg .x9 <<< (32 : Nat)) >>> (32 : Nat) = _
    rw [h9, hn]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨h0, h1, hb⟩ := VerifyDecodeNodeWords.chain raw 20640 bit d
  simp only [hp]
  refine ⟨t, hst, rfl, rfl, hLo.trans h0.symm, hHi.trans h1.symm, hBit.trans ?_,
    SymState.regsPreserved (st := unpack.res.st) rfl s _, ?_⟩
  · exact congrArg (BitVec.ofNat 64) hb.symm
  · apply SymState.memEqOutside
    intro kv hk p ha
    have hh := ha (0x2cc0, 0x2cd8) (by simp)
    simp only [unpack.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> intro he
    · change p = 0x2cd0#64 at he
      simp [he] at hh
    · change p = 0x2cc8#64 at he
      simp [he] at hh
    · change p = 0x2cc0#64 at he
      simp [he] at hh

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSaltSlot
