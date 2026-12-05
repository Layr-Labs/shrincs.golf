import ShrincsGolf.Riscv
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.D180GammaData

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

def gammaHalfword (i : Nat) : BitVec 16 :=
  gammaVerifyByte (i + 1) ++ gammaVerifyByte i

def gammaBit (p : Word) : Word :=
  ((gammaByte (p.toNat / 8)).zeroExtend 64 >>> ((p &&& 7#64).toNat % 64)) &&& 1#64

structure GammaGap where
  pos : Word
  value : Word
  cost : Nat
  deriving DecidableEq

/-- The gap loop accounts for twelve instructions per bit and one extra
    counter increment for each leading zero. -/
def gammaRead : Nat → Word → Word → Word → Option GammaGap
  | 0, _, _, _ => none
  | fuel + 1, p, a, remaining =>
      if p.toNat < 12608 then
        let a' := (a <<< 1) + gammaBit p
        let next := (if a' = 0 then remaining + 2 else remaining) + (-1 : Word)
        let cost := if a' = 0 then 13 else 12
        if next = 0 then
          some ⟨p + 1, a', cost⟩
        else
          (gammaRead fuel (p + 1) a' next).map fun g => { g with cost := cost + g.cost }
      else none

structure GammaCursor where
  pos : Word
  rank : Word
  cost : Nat
  deriving DecidableEq

def gammaAnchor (block : Nat) : GammaCursor :=
  ⟨(gammaHalfword (4 * block + 2)).zeroExtend 64, (gammaHalfword (4 * block)).zeroExtend 64, 0⟩

def gammaAdvance (c : GammaCursor) : Option GammaCursor :=
  (gammaRead 21 c.pos 0 1).map fun g =>
    ⟨g.pos, c.rank + g.value, c.cost + (g.cost + 5)⟩

def gammaWalk : Nat → GammaCursor → Option GammaCursor
  | 0, c => some c
  | n + 1, c => (gammaAdvance c).bind (gammaWalk n)

def gammaMaxGapCycles : Nat := 10735

def gammaCheckRow (bound i : Nat) (c : GammaCursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ bound

def gammaCheckFrom (bound : Nat) : Nat → Nat → GammaCursor → Bool
  | 0, i, c => gammaCheckRow bound i c
  | n + 1, i, c =>
      gammaCheckRow bound i c &&
        match gammaAdvance c with
        | none => false
        | some next => gammaCheckFrom bound n (i + 1) next

def gammaCheckBlock (b : Nat) : Bool :=
  if b < 21 then
    gammaCheckFrom gammaMaxGapCycles (min 255 (5351 - 256 * b)) (256 * b) (gammaAnchor b)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gammaCheck : allBelow gammaCheckBlock 0 5 = true := by decide +kernel

theorem gammaCheckFrom_spec {bound fuel i : Nat} {c : GammaCursor}
    (h : gammaCheckFrom bound fuel i c = true) {n : Nat} (hn : n ≤ fuel) :
    ∃ out, gammaWalk n c = some out ∧ gammaCheckRow bound (i + n) out = true := by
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

/-- Every legal lookup returns the original rank. The same check bounds the
    gap-loop cost of every prefix in every anchor block. -/
theorem gammaLookup_spec (k : Nat) (hk : k < 5352) :
    ∃ out, gammaWalk (k % 256) (gammaAnchor (k / 256)) = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ gammaMaxGapCycles := by
  have hb : k / 256 < 21 := by omega
  have hi : 256 * (k / 256) + k % 256 = k := Nat.div_add_mod k 256
  have hblock := allBelow_spec gammaCheckBlock 5 0 gammaCheck (k / 256) (by omega)
  simp only [Nat.zero_add, gammaCheckBlock, hb, if_true] at hblock
  obtain ⟨out, hout, hrow⟩ := gammaCheckFrom_spec hblock
    (by omega : k % 256 ≤ min 255 (5351 - 256 * (k / 256)))
  rw [hi, gammaCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

def gammaOrigin : GammaCursor := ⟨0, 0, 0⟩

def gammaSignMaxGapCycles : Nat := 181592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gammaSignCheck : gammaCheckFrom gammaSignMaxGapCycles 5351 0 gammaOrigin = true := by
  decide +kernel

/-- Starting at rank zero and bit zero, the signing decoder traverses the same ranks. -/
theorem gammaSignLookup_spec (k : Nat) (hk : k < 5352) :
    ∃ out, gammaWalk k gammaOrigin = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ gammaSignMaxGapCycles := by
  obtain ⟨out, hout, hrow⟩ := gammaCheckFrom_spec gammaSignCheck (by omega : k ≤ 5351)
  rw [Nat.zero_add, gammaCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4
