import ShrincsGolfCandidate.S2795.Params
import ShrincsGolfCandidate.S2795.FracCodec

/-!
# Signature bytes (`Codec.lean`)

* bytes 0 to 2534: low 120 bits of the guard value, 132 chain values and 36 Merkle nodes;
* 65 bytes: low 104 bits of the 5 carried remainders (top sibling, `auth0` of layers 0 to 3);
* 27 bytes: low 88 bits of the salt, then bit 120 of the guard and of chain values 0 to 126;
* 162 bytes: one mixed-radix number (`smallRad`). A number at or above the product of the radices is rejected, so signature bytes
  and parsed signatures correspond one to one.
-/

namespace ShrincsGolfCandidate.S2795

open ShrincsGolf

abbrev Sig := Bytes S_BYTES

structure ParsedSig where
  r : RVal
  ctr : Fin 4 → Nat
  authTopRem : Nat
  auth0Rem : Fin 4 → Nat
  guard : Node
  chains : Fin N_CHAINS → Node
  merkle : Fin N_MERKLE → Node
  deriving DecidableEq

/-- Slot 0 is the guard, slots 1 to 132 are the chain values. -/
def ParsedSig.chainLike (p : ParsedSig) (i : Nat) : Node :=
  if i = 0 then p.guard else if h : i - 1 < N_CHAINS then p.chains ⟨i - 1, h⟩ else 0
def ParsedSig.node (p : ParsedSig) (j : Nat) : Node := if h : j < N_MERKLE then p.merkle ⟨j, h⟩ else 0
def ParsedSig.carried (p : ParsedSig) (c : Nat) : Nat :=
  if c = 0 then p.authTopRem else if h : c - 1 < 4 then p.auth0Rem ⟨c - 1, h⟩ else 0

/-- Parsed signatures that have an encoding. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin 4, p.ctr l < htMaxCtr l.val) ∧ p.authTopRem < AUTH_TOP_HI_RADIX * 2 ^ 104 ∧
  (∀ l : Fin 4, p.auth0Rem l < htAuth0HiRadix l.val * 2 ^ 104) ∧ InStep1 p.guard ∧
  (∀ i, InChain (p.chains i)) ∧ ∀ j : Fin N_MERKLE, InMerkle (wireMerkleExtra j.val) (p.merkle j)

/-! ### Carried values -/

/-- Layer 3's top sibling (a doubled node): remainder and carried part. -/
def authTopStrip (nd : Node) : Nat × Nat := (nd.toNat / HMSG_T, nd.toNat % HMSG_T)
def authTopJoin (rem carry : Nat) : Option Node :=
  let v := rem * HMSG_T + carry
  if v < MERKLE_RADIX 1 then some (BitVec.ofNat 129 v) else none

/-- Lowest path node of a layer (a leaf: doubled in layer 3, single below). The radix is split by layer so that it stays a
literal: the kernel never multiplies an open radix digit by `2 ^ LO_A`. -/
def auth0Radix (l : Nat) : Nat := if l = 3 then MERKLE_RADIX 1 else MERKLE_RADIX 0
theorem auth0Radix_eq (l : Nat) : auth0Radix l = MERKLE_RADIX (htLeafExtra l) := by
  by_cases h : l = 3 <;> simp only [auth0Radix, htLeafExtra, h, ↓reduceIte]
def auth0Strip (l : Nat) (nd : Node) : Nat × Nat := (nd.toNat / htCarryT l, nd.toNat % htCarryT l)
def auth0Join (l rem carry : Nat) : Option Node :=
  let v := rem * htCarryT l + carry
  if v < auth0Radix l then some (BitVec.ofNat 129 v) else none

/-! ### Mixed-radix part -/

/-- Radices: 4 counters, 5 top digits of carried remainders, 5 chain bits, 9 salt bits, guard, chains, Merkle nodes. -/
def smallRad : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 2 ^ 5, 2 ^ 9, HI_1]
  ++ List.replicate N_CHAINS HI_A ++ (List.range N_MERKLE).map fun j => mHi (wireMerkleExtra j)

theorem smallRad_length : smallRad.length = 180 := by decide +kernel
/-- The wire has room. -/
theorem smallRad_prod : smallRad.prod ≤ 2 ^ (8 * SMALL_BYTES) := by decide +kernel

def smallDigits (p : ParsedSig) : List Nat :=
  [p.ctr 0, p.ctr 1, p.ctr 2, p.ctr 3, p.authTopRem / 2 ^ 104,
   p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
   ((List.range 5).map fun k => if (p.chainLike (128 + k)).getLsbD 120 then 2 ^ k else 0).sum,
   p.r.toNat / 2 ^ 88, p.guard.toNat / 2 ^ 121]
  ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
  ++ (List.range N_MERKLE).map fun j => (p.node j).toNat / 2 ^ 120

/-! ### Encoder and decoder -/

abbrev OFF_CARRY : Nat := 8 * REGION0_BYTES
abbrev OFF_SALT : Nat := OFF_CARRY + 8 * REGION1_BYTES
abbrev OFF_MID : Nat := OFF_SALT + 88
abbrev OFF_SMALL : Nat := OFF_SALT + 8 * REGION2_BYTES

/-- Bit vector with the given bits. -/
def ofBits : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f n) (ofBits n f)

def encodeSig (p : ParsedSig) : Sig :=
  let small := FracCodec.encode smallRad (smallDigits p)
  ofBits (8 * S_BYTES) fun k =>
    if k < OFF_CARRY then
      (if k / 120 < 1 + N_CHAINS then p.chainLike (k / 120) else p.node (k / 120 - (1 + N_CHAINS))).getLsbD (k % 120)
    else if k < OFF_SALT then (p.carried ((k - OFF_CARRY) / 104)).testBit ((k - OFF_CARRY) % 104)
    else if k < OFF_MID then p.r.getLsbD (k - OFF_SALT)
    else if k < OFF_SMALL then (p.chainLike (k - OFF_MID)).getLsbD 120
    else small.testBit (k - OFF_SMALL)

def decodeSig (raw : Sig) : Option ParsedSig :=
  match FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat with
  | none => none
  | some ds =>
    let d (k : Nat) : Nat := ds.getD k 0
    let lo (i : Nat) : Nat := (raw.extractLsb' (120 * i) 120).toNat
    let carry (c : Nat) : Nat := (raw.extractLsb' (OFF_CARRY + 104 * c) 104).toNat + d (4 + c) * 2 ^ 104
    let bit (i : Nat) : Bool := if i < 128 then raw.getLsbD (OFF_MID + i) else (d 9).testBit (i - 128)
    let chain (i : Nat) : Node := BitVec.ofNat 129 (lo i + (if bit i then 2 ^ 120 else 0) + d (11 + i) * 2 ^ 121)
    some {
      r := BitVec.ofNat R_BITS ((raw.extractLsb' OFF_SALT 88).toNat + d 10 * 2 ^ 88)
      ctr := fun l => d l.val
      authTopRem := carry 0
      auth0Rem := fun l => carry (l.val + 1)
      guard := chain 0
      chains := fun i => chain (1 + i.val)
      merkle := fun j => BitVec.ofNat 129 (lo (1 + N_CHAINS + j.val) + d (12 + N_CHAINS + j.val) * 2 ^ 120) }

end ShrincsGolfCandidate.S2795
