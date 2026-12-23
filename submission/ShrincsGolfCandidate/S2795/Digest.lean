-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Params

namespace ShrincsGolfCandidate.S2795

def dgRaw (a : BitVec 256) : Nat :=
  (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 6).toNat * 2 ^ 64 + (a.extractLsb' 192 10).toNat * 2 ^ 70
def dgF1 (a : BitVec 256) : Nat := (a.extractLsb' 70 58).toNat
def dgF2 (a : BitVec 256) : Nat := (a.extractLsb' 128 64).toNat
def dgF3 (a : BitVec 256) : Nat := (a.extractLsb' 202 54).toNat

def dgGate (a : BitVec 256) : Nat := dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID

def dgOK (a : BitVec 256) : Prop :=
  dgF1 a < HMSG_Q1 * HMSG_BASE ∧ dgF2 a < HMSG_Q2 * HMSG_MID ∧ dgF3 a < HMSG_Q3 * HMSG_MID ∧ dgGate a < HMSG_K * HMSG_T
instance (a : BitVec 256) : Decidable (dgOK a) := by unfold dgOK; infer_instance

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

def decodeHMsg (a : BitVec 256) : Option (GoodDigest × Nat) :=
  if dgOK a then some (⟨dgPos a, dgChoice a⟩, dgGate a % HMSG_T) else none

def decodeHMsgTarget (target : Nat → Nat) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsg a with
  | some (gd, c) => if c = target gd.pos.lf3.val then some gd else none
  | none => none

abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K

end ShrincsGolfCandidate.S2795
