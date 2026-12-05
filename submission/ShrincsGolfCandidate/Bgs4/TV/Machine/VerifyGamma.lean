import ShrincsGolfCandidate.Bgs4.TV.D180Gamma
import ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyGammaData

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyGamma

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

/-- The buffered byte carries a sentinel above its unread high bits. -/
structure Buffer where
  index : Nat
  bits : Word

structure Read where
  buffer : Buffer
  bit : Word
  cost : Nat

structure Prefix where
  buffer : Buffer
  zeros : Word
  cost : Nat

structure Suffix where
  buffer : Buffer
  rankGap : Word
  cost : Nat

structure Cursor where
  buffer : Buffer
  rank : Word
  cost : Nat

def gammaHalfword (i : Nat) : BitVec 16 :=
  prunedVerifyGammaByte (i + 1) ++ prunedVerifyGammaByte i

def gammaAnchor (block : Nat) : GammaCursor :=
  ⟨(gammaHalfword (4 * block + 2)).zeroExtend 64, (gammaHalfword (4 * block)).zeroExtend 64, 0⟩

def byteWithSentinel (i : Nat) : Word :=
  (prunedVerifyGammaByte (168 + i)).zeroExtend 64 ||| 256#64

def startBuffer (p : Word) : Buffer :=
  let i := p.toNat / 8
  ⟨i, byteWithSentinel i >>> ((p &&& 7#64).toNat % 64)⟩

def takeBit (b : Buffer) : Option Read :=
  if b.bits >>> 1 = 0#64 then
    if b.index + 1 < 1564 then
      let fresh := byteWithSentinel (b.index + 1)
      some ⟨⟨b.index + 1, fresh >>> 1⟩, fresh &&& 1#64, 10⟩
    else none
  else some ⟨⟨b.index, b.bits >>> 1⟩, b.bits &&& 1#64, 3⟩

def scanPrefix : Nat → Word → Buffer → Option Prefix
  | 0, _, _ => none
  | fuel + 1, zeros, b => (takeBit b).bind fun next =>
    if next.bit = 0#64 then
      (scanPrefix fuel (zeros + 1#64) next.buffer).map fun out =>
        { out with cost := next.cost + 3 + out.cost }
    else some ⟨next.buffer, zeros, next.cost + 1⟩

def scanSuffix : Nat → Word → Buffer → Option Suffix
  | 0, a, b => some ⟨b, a, 0⟩
  | n + 1, a, b => (takeBit b).bind fun next =>
    (scanSuffix n ((a <<< 1) ||| next.bit) next.buffer).map fun out =>
      { out with cost := next.cost + 4 + out.cost }

def gammaAdvance (c : Cursor) : Option Cursor := do
  let pref ← scanPrefix 10 0 c.buffer
  let gap ← scanSuffix pref.zeros.toNat 1 pref.buffer
  pure ⟨gap.buffer, c.rank + gap.rankGap, c.cost + (6 + pref.cost + gap.cost)⟩

def gammaWalk : Nat → Cursor → Option Cursor
  | 0, c => some c
  | n + 1, c => (gammaAdvance c).bind (gammaWalk n)

def gammaMaxGapCycles : Nat := 3617

def gammaCheckRow (i : Nat) (c : Cursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ 3611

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
  if b < 42 then
    (gammaAnchor b).pos.toNat / 8 < 1564 &&
      gammaCheckFrom (min 127 (5351 - 128 * b)) (128 * b) (anchorCursor b)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gammaCheck : allBelow gammaCheckBlock 0 6 = true := by decide +kernel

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
    (gammaAnchor (k / 128)).pos.toNat / 8 < 1564 ∧
    ∃ out, gammaWalk (k % 128) (anchorCursor (k / 128)) = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ 3611 := by
  have hb : k / 128 < 42 := by omega
  have hi : 128 * (k / 128) + k % 128 = k := Nat.div_add_mod k 128
  have hblock := allBelow_spec gammaCheckBlock 6 0 gammaCheck (k / 128) (by omega)
  simp only [Nat.zero_add, gammaCheckBlock, hb, if_true, Bool.and_eq_true, decide_eq_true_eq] at hblock
  obtain ⟨out, hout, hrow⟩ := gammaCheckFrom_spec hblock.2
    (by omega : k % 128 ≤ min 127 (5351 - 128 * (k / 128)))
  rw [hi, gammaCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨hblock.1, out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyGamma
