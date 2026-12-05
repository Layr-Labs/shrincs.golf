import ShrincsGolfCandidate.V3.LongSpec
import ShrincsGolfCandidate.V3.CounterArithmetic

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits BgsCode

abbrev Short := Bytes 2935
abbrev groupSize := CounterWire.groupSize
abbrev capGroups := CounterWire.capGroups
abbrev pack := CounterWire.pack

def validShort (w : Short) : Prop := CounterWire.validGroups (CounterWire.readShort w).2

instance (w : Short) : Decidable (validShort w) :=
  inferInstanceAs (Decidable ((CounterWire.readShort w).2.rank.toNat < CounterWire.simplexCard))

def groupIndex (w : Short) : Fin 5 → Nat := CounterWire.index (CounterWire.readShort w).2

def counterAt (s : Sig) : Fin 5 → Nat :=
  ![s.ctrFts.toNat, (s.ht 0).ctr.toNat, (s.ht 1).ctr.toNat, (s.ht 2).ctr.toNat, (s.ht 3).ctr.toNat]

def restore (w : Short) (j : Fin 5 → Nat) : Sig :=
  decodeSigLong (CounterWire.unpack w j)

def decodeSig (w : Short) : Sig := restore w (fun _ => 0)

def encodeSig (s : Sig) : Short := pack (encodeSigLong s)

theorem encodeSig_eq (s : Sig) :
    encodeSig s = CounterWire.writeShort (sigPayload s) (CounterWire.compress (sigRaw s)) := by
  unfold encodeSig pack encodeSigLong CounterWire.pack
  rw [CounterWire.read_writeLong]

theorem validShort_encodeSig (s : Sig) (h : CounterWire.inSimplex (sigRaw s)) :
    validShort (encodeSig s) := by
  unfold validShort
  rw [encodeSig_eq, CounterWire.read_writeShort]
  exact CounterWire.compress_valid (sigRaw s) h

theorem pack_restore (w : Short) (hw : validShort w) (j : Fin 5 → Nat) (_hj : ∀ i, j i < groupSize i) :
    encodeSig (restore w j) = w := by
  rw [encodeSig, restore, encodeSigLong_decodeSigLong]
  exact CounterWire.pack_unpack w hw j

theorem encodeSig_decodeSig (w : Short) (hw : validShort w) : encodeSig (decodeSig w) = w := by
  apply pack_restore w hw
  intro i
  fin_cases i <;> decide

theorem raw_long (b : Bytes 2938) (i : Fin 5) :
    CounterWire.raw (CounterWire.readLong b).2 i = counterAt (decodeSigLong b) i := by
  fin_cases i <;> rfl

theorem restore_counter (w : Short) (hw : validShort w) (j : Fin 5 → Nat) (i : Fin 5) :
    counterAt (restore w j) i = groupSize i * groupIndex w i + j i % groupSize i := by
  rw [restore, ← raw_long]
  simp only [CounterWire.unpack, CounterWire.read_writeLong]
  exact CounterWire.raw_expand _ hw j i

theorem restore_ctr (w : Short) (hw : validShort w) (j : Fin 5 → Nat) (i : Fin 5) (hj : j i < groupSize i) :
    counterAt (restore w j) i = groupSize i * groupIndex w i + j i := by
  rw [restore_counter w hw, Nat.mod_eq_of_lt hj]

theorem restore_encodeSig (s : Sig) (h : CounterWire.inSimplex (sigRaw s)) :
    restore (encodeSig s) (fun i => counterAt s i % groupSize i) = s := by
  have hraw : (CounterWire.readLong (encodeSigLong s)).2 = sigRaw s := by
    unfold encodeSigLong; rw [CounterWire.read_writeLong]
  have rawEq (i : Fin 5) : CounterWire.raw (CounterWire.readLong (encodeSigLong s)).2 i = counterAt s i := by
    rw [hraw]; fin_cases i <;> rfl
  unfold restore encodeSig
  simp_rw [← rawEq]
  exact (congrArg decodeSigLong (CounterWire.unpack_pack (encodeSigLong s) (by rw [hraw]; exact h))).trans
    (decodeSigLong_encodeSigLong s)

end ShrincsGolfCandidate.V3.Spec
