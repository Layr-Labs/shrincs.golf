import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplex
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeToRank

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodesEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000

structure Ready (s : MachineState) (raw : Bytes SIG_BYTES) : Prop where
  start : VerifyDecodeBarCounter.ChainStart s
  sp : s.getReg .x2 = stack
  returnSlot : s.getMem savedReturn = 0x1050#64
  saved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64
  quotients : ∀ i, s.getMem (WireSlots.quotientAddr i) =
      (WireSlots.quotient (sigParts (WireCodec.decodeSig raw)) i).extractLsb' 0 64 ∧
    s.getMem (WireSlots.quotientAddr i + 8#64) =
      (WireSlots.quotient (sigParts (WireCodec.decodeSig raw)) i).extractLsb' 64 64
  counters : ∀ i, s.getWord32 (WireSlots.counterAddr i) =
    BitVec.ofNat 32 ((sigParts (WireCodec.decodeSig raw)).ctr i)
  digits : ∀ j < 173, s.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139)
  lastDigit : s.getReg .x8 = BitVec.ofNat 64 (tail raw / 139 ^ 172 % 139)
  saltBit : s.getReg .x9 = BitVec.ofNat 64 (tail raw / 139 ^ 173 % 2)
  saltSrc : s.getReg .x18 = 0xa60#64
  alignMask : s.getReg .x19 = 8589934584#64

/-- On a valid tail, decode all quotient and counter fields and enter the
    loop that combines the decoded digits with the wire's node payloads. -/
theorem run (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hValid : (WireCodec.decodeSig raw).validTail = true)
    (hpc : s.pc = verify_pc_unpack_signature) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hret : s.getReg .x1 = 0x1050#64)
    (hSaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64) (hl : Loaded s msg pk raw) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 28558 ∧ Steps verifyImage s steps cycles t ∧
      Ready t raw ∧ Loaded t msg pk raw := by
  obtain ⟨a, b, u, hab, hb, hsu, huSp, huRet, huSaved, huLoaded, hu⟩ :=
    VerifyDecodeToRank.run s msg pk raw hpc hsp hret hSaved hl
  have hu' : VerifyDecodeToRank.Ready u raw := by simpa only [hValid, if_true] using hu
  obtain ⟨hr, hq⟩ := (VerifyDecodeCodec.valid raw).mp hValid
  obtain ⟨c, d, t, hcd, hd, hut, htStart, htMem, htRegs, htC⟩ :=
    VerifyDecodeSimplex.run u msg pk raw ⟨VerifyDecodeCodec.rank raw, hr⟩ hu'.pc huSp hu'.rank huLoaded hu'.remainders
  have hp := VerifyDecodeCodec.parts_eq raw hr hq
  refine ⟨a + c, b + d, t, by omega, by omega, hsu.trans hut, ?_,
    huLoaded.of_frame htMem (by decide) (by decide) (by decide)⟩
  refine ⟨htStart, (htRegs .x2 (by decide)).trans huSp, (htMem _ (by decide)).trans huRet,
    (htMem _ (by decide)).trans huSaved, ?_, ?_, ?_,
    (htRegs .x8 (by decide)).trans hu'.lastDigit, (htRegs .x9 (by decide)).trans hu'.saltBit,
    (htRegs .x18 (by decide)).trans hu'.saltSrc, (htRegs .x19 (by decide)).trans hu'.alignMask⟩
  · intro i
    have hpart : WireSlots.quotient (sigParts (WireCodec.decodeSig raw)) i =
        BitVec.ofNat 128 (VerifyDecodeCodec.quotient raw i) := by
      rw [hp]
      fin_cases i <;> rfl
    rw [hpart]
    exact ⟨(htMem _ (by fin_cases i <;> decide)).trans (hu'.quotients i i.isLt).1,
      (htMem _ (by fin_cases i <;> decide)).trans (hu'.quotients i i.isLt).2⟩
  · intro i
    rw [hp]
    exact htC i
  · intro j hj
    rw [htMem.getByte (by decide) _ (by
      intro r hr
      have he := List.mem_singleton.mp hr
      subst r
      rw [VerifyDecodeDigits.addr_nat j (by omega)]
      exact .inr ((by decide : 0x2f80 ≤ digits.toNat).trans (Nat.le_add_right _ _)))]
    exact hu'.digits j hj

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodesEntry
