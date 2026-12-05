import ShrincsGolf.Riscv
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.D180GammaData

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

def gammaHalfword (i : Nat) : BitVec 16 :=
  gammaByte (i + 1) ++ gammaByte i

/-- The payload word at byte offset `244 + q` (the decoder's `lwu`), zero-extended. -/
def gammaWordAt (q : Word) : Word :=
  (gammaWord32 ((244 + q.toNat) / 4)).zeroExtend 64

/-- A payload word load at offset `q` is aligned and stays inside the table. -/
def gammaWordOk (q : Word) : Bool :=
  q.toNat % 4 == 0 && 244 + q.toNat + 4 ≤ 1808

structure GammaGap where
  q : Word
  w : Word
  value : Word
  cost : Nat
  deriving DecidableEq

def gammaQ (q w : Word) : Word := if w = 1#64 then q + 4#64 else q

def gammaW (q w : Word) : Word := if w = 1#64 then gammaWordAt (q + 4#64) ||| 0x100000000#64 else w

def gammaA (a w' : Word) : Word := (a <<< 1) ||| (w' &&& 1#64)

def gammaM (a' m : Word) : Word := if a' = 0#64 then m <<< 1 else m

def gammaCost (w a' : Word) : Nat := (if w = 1#64 then 4 else 0) + (if a' = 0#64 then 8 else 7)

/-- One bit per iteration from the sentinel-terminated bit buffer `w` (refilled from the
    next payload word when only the sentinel is left). `m` is the leading-zero marker:
    the gap is complete once the accumulator reaches `m`. -/
def gammaRead : Nat → Word → Word → Word → Word → Option GammaGap
  | 0, _, _, _, _ => none
  | fuel + 1, q, w, a, m =>
      if gammaWordOk (gammaQ q w) then
        if BitVec.ult (gammaA a (gammaW q w)) (gammaM (gammaA a (gammaW q w)) m) then
          (gammaRead fuel (gammaQ q w) (gammaW q w >>> 1) (gammaA a (gammaW q w))
            (gammaM (gammaA a (gammaW q w)) m)).map
            fun g => { g with cost := gammaCost w (gammaA a (gammaW q w)) + g.cost }
        else
          some ⟨gammaQ q w, gammaW q w >>> 1, gammaA a (gammaW q w), gammaCost w (gammaA a (gammaW q w))⟩
      else none

structure GammaCursor where
  q : Word
  w : Word
  rank : Word
  cost : Nat
  deriving DecidableEq

def gammaAnchorPos (block : Nat) : Word := (gammaHalfword (4 * block + 2)).zeroExtend 64

def gammaAnchorQ (block : Nat) : Word := (gammaAnchorPos block >>> 5) <<< 2

/-- The cursor after the nine buffer-initialisation instructions. -/
def gammaAnchor (block : Nat) : GammaCursor :=
  ⟨gammaAnchorQ block,
    (gammaWordAt (gammaAnchorQ block) ||| 0x100000000#64) >>> ((gammaAnchorPos block &&& 31#64).toNat % 64),
    (gammaHalfword (4 * block)).zeroExtend 64, 9⟩

def gammaAdvance (c : GammaCursor) : Option GammaCursor :=
  (gammaRead 21 c.q c.w 0#64 1#64).map fun g =>
    ⟨g.q, g.w, c.rank + g.value, c.cost + (g.cost + 5)⟩

def gammaWalk : Nat → GammaCursor → Option GammaCursor
  | 0, c => some c
  | n + 1, c => (gammaAdvance c).bind (gammaWalk n)

def gammaMaxGapCycles : Nat := 2642

def gammaCheckRow (i : Nat) (c : GammaCursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ gammaMaxGapCycles

def gammaCheckFrom : Nat → Nat → GammaCursor → Bool
  | 0, i, c => gammaCheckRow i c
  | n + 1, i, c =>
      gammaCheckRow i c &&
        match gammaAdvance c with
        | none => false
        | some next => gammaCheckFrom n (i + 1) next

def gammaCheckBlock (b : Nat) : Bool :=
  if b < 61 then
    gammaWordOk (gammaAnchorQ b) && gammaCheckFrom (min 87 (5351 - 88 * b)) (88 * b) (gammaAnchor b)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gammaCheck : allBelow gammaCheckBlock 0 8 = true := by decide +kernel

theorem gammaCheckFrom_spec {fuel i : Nat} {c : GammaCursor}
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

/-- Every legal lookup returns the original rank. The same check bounds the
    gap-loop cost of every prefix in every anchor block. -/
theorem gammaLookup_spec (k : Nat) (hk : k < 5352) :
    gammaWordOk (gammaAnchorQ (k / 88)) = true ∧
    ∃ out, gammaWalk (k % 88) (gammaAnchor (k / 88)) = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ gammaMaxGapCycles := by
  have hb : k / 88 < 61 := by omega
  have hi : 88 * (k / 88) + k % 88 = k := Nat.div_add_mod k 88
  have hblock := allBelow_spec gammaCheckBlock 8 0 gammaCheck (k / 88) (by omega)
  simp only [Nat.zero_add, gammaCheckBlock, hb, if_true, Bool.and_eq_true] at hblock
  obtain ⟨out, hout, hrow⟩ := gammaCheckFrom_spec hblock.2
    (by omega : k % 88 ≤ min 87 (5351 - 88 * (k / 88)))
  rw [hi, gammaCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨hblock.1, out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4
