-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Params

/-!
# Message digest (`Digest.lean`)

256 bits, lowest first: 64 raw bits; 6 raw bits and the 58-bit field `f1`; the 64-bit field `f2`; 10 raw bits and the 54-bit
field `f3`. Together 80 raw bits:

| bits | 9 | 9 | 8 | 2 | 6 | 4, 4 | 12 x 3 | 2 |
|---|---|---|---|---|---|---|---|---|
| use | `lf0` | `lf2` | low part of `v1` | low part of `v3` | `u` | leaves of rounds 0, 1 | rounds 2 to 13 | round 14 |

`f1 = v1 / 256 + 19 (v3 / 4 + 551 (word 0 + 173 (word 1 + 167 (word 14 + 143 q1))))`; `f2` and `f3` hold six middle words each and
the quotients `q2` and `q3`. `v1` and `v3` select the leaves of layers 1 and 3 (`pickLeaf`). The gate value `q1 * Q3 + q3` carries the
low part of the top sibling.
-/

namespace ShrincsGolfCandidate.S2795

def dgRaw (a : BitVec 256) : Nat :=
  (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 6).toNat * 2 ^ 64 + (a.extractLsb' 192 10).toNat * 2 ^ 70
def dgF1 (a : BitVec 256) : Nat := (a.extractLsb' 70 58).toNat
def dgF2 (a : BitVec 256) : Nat := (a.extractLsb' 128 64).toNat
def dgF3 (a : BitVec 256) : Nat := (a.extractLsb' 202 54).toNat

/-- Gate value. -/
def dgGate (a : BitVec 256) : Nat := dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID

/-- Accepted digests. -/
def dgOK (a : BitVec 256) : Prop :=
  dgF1 a < HMSG_Q1 * HMSG_BASE ∧ dgF2 a < HMSG_Q2 * HMSG_MID ∧ dgF3 a < HMSG_Q3 * HMSG_MID ∧ dgGate a < HMSG_K * HMSG_T
instance (a : BitVec 256) : Decidable (dgOK a) := by unfold dgOK; infer_instance

/-- First bit of the leaf of round `r` among the raw bits. -/
def leafBit (r : Nat) : Nat := if r < 2 then 34 + 4 * r else 42 + 3 * (r - 2)

def dgV1 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 18 % 256 + 256 * (dgF1 a % 19)
def dgV3 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 26 % 4 + 4 * (dgF1 a / 19 % 551)

theorem dgV1_lt (a : BitVec 256) : dgV1 a < lwTot 1 := by
  have := lwTot_eq.1; unfold dgV1; omega
theorem dgV3_lt (a : BitVec 256) : dgV3 a < lwTot 3 := by
  have := lwTot_eq.2; unfold dgV3; omega

def dgPos (a : BitVec 256) : HTPos where
  lf0 := ⟨dgRaw a % 512, Nat.mod_lt _ (by decide)⟩
  lf1 := ⟨pickLeaf 1 (dgV1 a), pickLeaf_lt (dgV1_lt a) (by decide)⟩
  lf2 := ⟨dgRaw a / 2 ^ 9 % 512, Nat.mod_lt _ (by decide)⟩
  lf3 := ⟨pickLeaf 3 (dgV3 a), pickLeaf_lt (dgV3_lt a) (by decide)⟩

def dgWord (a : BitVec 256) (r : Nat) : Nat :=
  if r = 0 then dgF1 a / (19 * 551)
  else if r = 1 then dgF1 a / (19 * 551 * 173)
  else if r < 8 then dgF2 a / 47 ^ (r - 2)
  else if r < 14 then dgF3 a / 47 ^ (r - 8)
  else dgF1 a / (19 * 551 * 173 * 167)

def dgChoice (a : BitVec 256) : Choice where
  u := Fin.ofNat 64 (dgRaw a / 2 ^ 28)
  lf r := ⟨dgRaw a / 2 ^ leafBit r.val % 2 ^ roundL r.val, Nat.mod_lt _ (by positivity)⟩
  wd r := Fin.ofNat _ (dgWord a r.val)

/-- The verifier's view: digest and carried part of the top sibling. -/
def decodeHMsg (a : BitVec 256) : Option (GoodDigest × Nat) :=
  if dgOK a then some (⟨dgPos a, dgChoice a⟩, dgGate a % HMSG_T) else none

/-- The signer needs the carry of its own top sibling. -/
def decodeHMsgTarget (target : Nat → Nat) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsg a with
  | some (gd, c) => if c = target gd.pos.lf3.val then some gd else none
  | none => none

/-- Hash answers per digest and carry, for a position of weight 1. -/
abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K

end ShrincsGolfCandidate.S2795
