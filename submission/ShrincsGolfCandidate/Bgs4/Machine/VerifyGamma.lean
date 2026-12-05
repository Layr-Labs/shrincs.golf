import ShrincsGolfCandidate.Bgs4.D180Gamma
import ShrincsGolfCandidate.Bgs4.Machine.VerifyGammaData

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyGamma

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

abbrev tableByte := prunedVerifyGammaByte

def gammaHalfword (i : Nat) : BitVec 16 := tableByte (i + 1) ++ tableByte i

def gammaAnchor (block : Nat) : GammaCursor :=
  ⟨(gammaHalfword (4 * block + 2)).zeroExtend 64, (gammaHalfword (4 * block)).zeroExtend 64, 0⟩

structure Buffer where
  index : Nat
  bits : Word
  count : Nat

structure Cursor where
  buffer : Buffer
  rank : Word
  cost : Nat

def streamWord (i : Nat) : Word :=
  let off := 84 + 4 * i
  (tableByte (off + 3) ++ tableByte (off + 2) ++ tableByte (off + 1) ++ tableByte off).zeroExtend 64

/-- Anchors store the aligned byte offset in the low eleven bits and the bit index in the high five. -/
def anchorWordIndex (p : Word) : Nat := (p &&& 2044#64).toNat / 4

def anchorBitOffset (p : Word) : Nat := p.toNat / 2048

def startBuffer (p : Word) : Buffer :=
  let i := anchorWordIndex p
  let r := anchorBitOffset p
  ⟨i, streamWord i >>> r, 32 - r⟩

def refill (b : Buffer) : Option (Buffer × Nat) :=
  if b.count < 19 then
    if b.index + 1 < 393 then
      some (⟨b.index + 1, b.bits ||| (streamWord (b.index + 1) <<< b.count), b.count + 32⟩, 8)
    else none
  else some (b, 1)

structure Prefix where
  bits : Word
  zeros : Nat
  cost : Nat

def scanPairs : Nat → Nat → Word → Option Prefix
  | 0, _, _ => none
  | fuel + 1, zeros, bits =>
    let pair := (bits &&& 3#64).toNat
    if pair = 0 then
      (scanPairs fuel (zeros + 2) (bits >>> 2)).map fun out => { out with cost := 5 + out.cost }
    else
      let last := 1 - pair % 2
      some ⟨bits >>> (last + 1), zeros + last, 2⟩

def gammaAdvance (c : Cursor) : Option Cursor := do
  let (b, refillCost) ← refill c.buffer
  if b.bits &&& 1#64 = 1#64 then
    pure ⟨{ b with bits := b.bits >>> 1, count := b.count - 1 }, c.rank + 1#64, c.cost + refillCost + 7⟩
  else
    let p ← scanPairs 5 1 (b.bits >>> 1)
    if 2 * p.zeros + 1 ≤ b.count then
      let base := (1#64 : Word) <<< p.zeros
      let gap := base + (p.bits &&& (base - 1#64))
      pure ⟨{ b with bits := p.bits >>> p.zeros, count := b.count - (2 * p.zeros + 1) },
        c.rank + gap, c.cost + refillCost + 22 + p.cost⟩
    else none

def gammaWalk : Nat → Cursor → Option Cursor
  | 0, c => some c
  | n + 1, c => (gammaAdvance c).bind (gammaWalk n)

def gammaMaxGapCycles : Nat := 4247

def gammaCheckRow (i : Nat) (c : Cursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ 4240

def gammaCheckFrom : Nat → Nat → Cursor → Bool
  | 0, i, c => gammaCheckRow i c
  | n + 1, i, c =>
      gammaCheckRow i c &&
        match gammaAdvance c with
        | none => false
        | some next => gammaCheckFrom n (i + 1) next

def anchorCursor (block : Nat) : Cursor :=
  let a := gammaAnchor block
  ⟨startBuffer a.pos, a.rank, 0⟩

def gammaCheckBlock (b : Nat) : Bool :=
  if b < 21 then
    anchorWordIndex (gammaAnchor b).pos < 393 &&
      gammaCheckFrom (min 255 (5351 - 256 * b)) (256 * b) (anchorCursor b)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gammaCheck : allBelow gammaCheckBlock 0 5 = true := by decide +kernel

theorem gammaCheckFrom_spec {fuel i : Nat} {c : Cursor}
    (h : gammaCheckFrom fuel i c = true) {n : Nat} (hn : n ≤ fuel) :
    ∃ out, gammaWalk n c = some out ∧ gammaCheckRow (i + n) out = true := by
  induction n generalizing fuel i c with
  | zero =>
    refine ⟨c, rfl, ?_⟩
    cases fuel with
    | zero => exact h
    | succ fuel =>
      rw [gammaCheckFrom, Bool.and_eq_true] at h
      exact h.1
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [gammaCheckFrom, Bool.and_eq_true] at h
      cases hnext : gammaAdvance c with
      | none => simp [hnext] at h
      | some next =>
        obtain ⟨out, hout, hrow⟩ := ih (by simpa [hnext] using h.2) (by omega : n ≤ fuel)
        exact ⟨out, by simp [gammaWalk, hnext, hout], by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrow⟩

/-- The checked walk returns the corresponding rank with a bound on the exact buffer operations. -/
theorem gammaLookup_spec (k : Nat) (hk : k < 5352) :
    anchorWordIndex (gammaAnchor (k / 256)).pos < 393 ∧
    ∃ out, gammaWalk (k % 256) (anchorCursor (k / 256)) = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ 4240 := by
  have hb : k / 256 < 21 := by omega
  have hi : 256 * (k / 256) + k % 256 = k := Nat.div_add_mod k 256
  have hblock := allBelow_spec gammaCheckBlock 5 0 gammaCheck (k / 256) (by omega)
  simp only [Nat.zero_add, gammaCheckBlock, hb, if_true, Bool.and_eq_true, decide_eq_true_eq] at hblock
  obtain ⟨out, hout, hrow⟩ := gammaCheckFrom_spec hblock.2
    (by omega : k % 256 ≤ min 255 (5351 - 256 * (k / 256)))
  rw [hi, gammaCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨hblock.1, out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerifyGamma
