import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField
import ShrincsGolfCandidate.F139_2846.Wire

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailBytes (source target)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField (bitAddress)
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem read_tail (s t : MachineState)
    (h : ∀ i < SignPackRunTailBytes.size, t.getByte (target i) = s.getByte (source i)) :
    readBuffer t 2752 WireLayout.TAIL_BYTES = readBuffer s 0xfff4d0 WireLayout.TAIL_BYTES := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_getLsbD _ _ _ _ hi, readBuffer_getLsbD _ _ _ _ hi]
  have hb : i / 8 < SignPackRunTailBytes.size := by
    change i < 8 * 174 at hi
    change i / 8 < 174
    omega
  exact congrArg (fun b : Byte => b.getLsbD (i % 8)) (h (i / 8) hb)

open private encodeParts from ShrincsGolfCandidate.F139_2846.Wire in
theorem encode_tail (sig : Sig) (h : CtrInBounds sig) :
    (unpackRegions (WireCodec.encodeSig sig)).tail = (encodeParts (sigParts sig) h).tail := by
  change (unpackRegions (encodeSig sig)).tail = _
  rw [encodeSig, dif_pos h, unpack_packRegions]

/-- At the final tail-store loop, a limb buffer containing the encoded tail
is copied exactly to the wire tail region. The following bit-field
initialization leaves these bytes available for the eventual return. -/
theorem emit_encoded_tail (s : MachineState) (sig : Sig)
    (hp : s.pc = 0x288c#64) (hsp : s.getReg .x2 = limbsBase)
    (hlimbs : readBuffer s 0xfff4d0 WireLayout.TAIL_BYTES = (unpackRegions (WireCodec.encodeSig sig)).tail) :
    ∃ t, Steps signImage s 1991 1991 t ∧ t.pc = 0x28ec#64 ∧
      readBuffer t 2752 WireLayout.TAIL_BYTES = (unpackRegions (WireCodec.encodeSig sig)).tail ∧
      (∀ j : Fin 17, t.getByte (bitAddress j.val) = 0#8) := by
  obtain ⟨t, hs, hpc, he, hz⟩ := SignPackRunBitField.emit_and_clear s hp hsp
  exact ⟨t, hs, hpc, (read_tail s t he).trans hlimbs, hz⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailCodec
