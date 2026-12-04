import ShrincsGolfCandidate.V3.LongSpec
import ShrincsGolfCandidate.V3.CounterArithmetic

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits BgsCode

abbrev Short := Bytes 2943
abbrev groupSize := CounterWire.groupSize
abbrev capGroups := CounterWire.capGroups
abbrev pack := CounterWire.pack

def groupIndex (w : Short) : Fin 5 → Nat := CounterWire.index (CounterWire.readShort w).2

def counterAt (s : Sig) : Fin 5 → Nat :=
  ![s.ctrFts.toNat, (s.ht 0).ctr.toNat, (s.ht 1).ctr.toNat, (s.ht 2).ctr.toNat, (s.ht 3).ctr.toNat]

def restore (w : Short) (j : Fin 5 → Nat) : Sig :=
  decodeSigLong (CounterWire.unpack w j)

def decodeSig (w : Short) : Sig := restore w (fun _ => 0)

def encodeSig (s : Sig) : Short := pack (encodeSigLong s)

theorem pack_restore (w : Short) (j : Fin 5 → Nat) (_hj : ∀ i, j i < groupSize i) :
    encodeSig (restore w j) = w := by
  rw [encodeSig, restore, encodeSigLong_decodeSigLong]
  exact CounterWire.pack_unpack w j

theorem encodeSig_decodeSig (w : Short) : encodeSig (decodeSig w) = w := by
  apply pack_restore
  intro i
  fin_cases i <;> decide

private theorem extractNested {w : Nat} (b : BitVec w) (a outer start n : Nat)
    (bound : start + n ≤ outer) :
    (b.extractLsb' a outer).extractLsb' start n = b.extractLsb' (a + start) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show start + i < outer by omega, Nat.add_assoc]

theorem raw_long (b : Bytes 2944) (i : Fin 5) :
    CounterWire.raw (CounterWire.readLong b).2 i = counterAt (decodeSigLong b) i := by
  fin_cases i
  · change (CounterWire.readLong b).2.fts.toNat = (((b.extractLsb' 23488 64).extractLsb' 55 9) ++ ((b.extractLsb' 23424 64).extractLsb' 48 16)).toNat
    apply congrArg BitVec.toNat
    simp (discharger := decide) only [CounterWire.readLong, CounterWire.splitAt, extractNested,
      Nat.reduceAdd, Nat.zero_add, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
  · change (CounterWire.readLong b).2.ht0.toNat = ((b.extractLsb' 23296 64).extractLsb' 41 23).toNat
    apply congrArg BitVec.toNat
    simp (discharger := decide) only [CounterWire.readLong, CounterWire.splitAt, extractNested,
      Nat.reduceAdd, Nat.zero_add, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
  · change (CounterWire.readLong b).2.ht1.toNat = (((b.extractLsb' 23424 64).extractLsb' 0 3) ++ ((b.extractLsb' 23360 64).extractLsb' 44 20)).toNat
    apply congrArg BitVec.toNat
    simp (discharger := decide) only [CounterWire.readLong, CounterWire.splitAt, extractNested,
      Nat.reduceAdd, Nat.zero_add, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
    exact (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := b) (start₂ := 23424) (start₁ := 23404) (len₂ := 3) (len₁ := 20) (by decide)).symm
  · change (CounterWire.readLong b).2.ht2.toNat = ((b.extractLsb' 23424 64).extractLsb' 3 23).toNat
    apply congrArg BitVec.toNat
    simp (discharger := decide) only [CounterWire.readLong, CounterWire.splitAt, extractNested,
      Nat.reduceAdd, Nat.zero_add, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
  · change (CounterWire.readLong b).2.ht3.toNat = ((b.extractLsb' 23424 64).extractLsb' 26 22).toNat
    apply congrArg BitVec.toNat
    simp (discharger := decide) only [CounterWire.readLong, CounterWire.splitAt, extractNested,
      Nat.reduceAdd, Nat.zero_add, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

theorem restore_counter (w : Short) (j : Fin 5 → Nat) (i : Fin 5) :
    counterAt (restore w j) i = groupSize i * groupIndex w i + j i % groupSize i := by
  rw [restore, ← raw_long]
  simp only [CounterWire.unpack, CounterWire.read_writeLong]
  exact CounterWire.raw_expand _ j i

theorem restore_ctr (w : Short) (j : Fin 5 → Nat) (i : Fin 5) (hj : j i < groupSize i) :
    counterAt (restore w j) i = groupSize i * groupIndex w i + j i := by
  rw [restore_counter, Nat.mod_eq_of_lt hj]

theorem restore_encodeSig (s : Sig) (h : ∀ i, counterAt s i < groupSize i * capGroups i) :
    restore (encodeSig s) (fun i => counterAt s i % groupSize i) = s := by
  have rawEq (i : Fin 5) : CounterWire.raw (CounterWire.readLong (encodeSigLong s)).2 i = counterAt s i := by
    rw [raw_long, decodeSigLong_encodeSigLong]
  unfold restore encodeSig
  simp_rw [← rawEq]
  exact (congrArg decodeSigLong (CounterWire.unpack_pack (encodeSigLong s) (by simpa only [rawEq] using h))).trans
    (decodeSigLong_encodeSigLong s)

end ShrincsGolfCandidate.V3.Spec
