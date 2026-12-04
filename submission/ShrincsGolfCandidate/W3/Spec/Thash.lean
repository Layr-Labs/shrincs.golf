import ShrincsGolfCandidate.W3.Spec.Frame

/-!
# Wave 3 Tweakable Hash Primitives (`OracleComp HashSpec`)

Typed oracle calls over the 10 domain-separated queries in `Frame.lean`. Each primitive issues
exactly one `HashSpec.query` and slices its 256-bit output into the expected type (`Bytes 16`,
`Bytes 16 × Bytes 16`, `Bytes 16 × BitVec 4`, or `BitVec 256`).
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### Output slicers and address coercions -/

def trunc128 (x : BitVec 256) : Bytes 16 := x.extractLsb' 0 128
/-- The 132-bit randomizer `R = (R_lo, R_hi4)`: bits `0..127` and `128..131` of `H(qR sk msg)`. -/
def truncR (x : BitVec 256) : Bytes 16 × BitVec 4 := (x.extractLsb' 0 128, x.extractLsb' 128 4)

/-- `rhc = (R_hi4 & 0xF) | (ctr << 4)` as a little-endian `u32` (28-bit counter). -/
def rhcOf (rhi : BitVec 4) (ctr : Nat) : Bytes 4 :=
  BitVec.cast (by decide) (leCat rhi (BitVec.ofNat 28 ctr))

/-- Low 4 bits of `rhc` (the high nibble of `R`). -/
def rhcRhi (rhc : Bytes 4) : BitVec 4 := rhc.extractLsb' 0 4

/-- Upper 28 bits of `rhc` (the `H_msg` counter). -/
def rhcCtr (rhc : Bytes 4) : BitVec 28 := rhc.extractLsb' 4 28

theorem rhcRhi_rhcOf (rhi : BitVec 4) (ctr : Nat) : rhcRhi (rhcOf rhi ctr) = rhi := by
  simp only [rhcRhi, rhcOf, BitVec.extractLsb'_cast, extractLsb'_leCat_left]

theorem rhcCtr_rhcOf (rhi : BitVec 4) (ctr : Nat) :
    rhcCtr (rhcOf rhi ctr) = BitVec.ofNat 28 ctr := by
  simp only [rhcCtr, rhcOf, BitVec.extractLsb'_cast, extractLsb'_leCat_right]

theorem rhcOf_ctr_inj {rhi : BitVec 4} {c₁ c₂ : Nat} (h₁ : c₁ < 2 ^ 28) (h₂ : c₂ < 2 ^ 28)
    (h : rhcOf rhi c₁ = rhcOf rhi c₂) : c₁ = c₂ := by
  have h' := congrArg (fun x => (rhcCtr x).toNat) h
  simp only [rhcCtr_rhcOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h'
  exact h'
def splitPrf2 (x : BitVec 256) : Bytes 16 × Bytes 16 :=
  (x.extractLsb' 0 128, x.extractLsb' 128 128)

def layerByte (l : Fin 5) : Byte := BitVec.ofNat 8 l.val
def addr48 (n : Nat) : BitVec 48 := BitVec.ofNat 48 n
def addr16 (n : Nat) : BitVec 16 := BitVec.ofNat 16 n
def pos48 (pos : BitVec 43) : BitVec 48 := pos.setWidth 48

theorem layerByte_inj {l₁ l₂ : Fin 5} (h : layerByte l₁ = layerByte l₂) : l₁ = l₂ := by
  have h' := congrArg BitVec.toNat h
  simp only [layerByte, BitVec.toNat_ofNat] at h'
  have h1 : l₁.val < 2 ^ 8 := by omega
  have h2 : l₂.val < 2 ^ 8 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
  exact Fin.ext h'

theorem pos48_inj {p₁ p₂ : BitVec 43} (h : pos48 p₁ = pos48 p₂) : p₁ = p₂ := by
  have h' := congrArg BitVec.toNat h
  simp only [pos48, BitVec.toNat_setWidth] at h'
  have h1 : p₁.toNat < 2 ^ 48 := Nat.lt_trans p₁.isLt (by decide)
  have h2 : p₂.toNat < 2 ^ 48 := Nat.lt_trans p₂.isLt (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
  exact BitVec.eq_of_toNat_eq h'

/-! ### Typed oracle primitives -/

def hashR (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Bytes 16 × BitVec 4) :=
  truncR <$> HashSpec.query (qR sk msg)

def hashHmsg (rlo : Bytes 16) (rhc : Bytes 4) (msg : Message) :
    OracleComp HashSpec (BitVec 256) :=
  HashSpec.query (qHmsg rlo rhc msg)

def hashPrf2Wots (layer : Fin 5) (treeIdx leafIdx pairIdx : Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × Bytes 16) :=
  splitPrf2 <$>
    HashSpec.query (qPrf2Wots (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 pairIdx) sk)

def hashChain (layer : Fin 5) (treeIdx leafIdx chainIdx step : Nat) (node : Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$>
    HashSpec.query (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx)
      (addr16 chainIdx) (addr16 step) node)

def hashWotsPk (layer : Fin 5) (treeIdx leafIdx : Nat) (pks : Fin 20 → Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$>
    HashSpec.query (qWotsPk (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) pks)

def hashXmssNode (layer : Fin 5) (treeIdx height nodeIdx : Nat) (left right : Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$>
    HashSpec.query (qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 nodeIdx)
      left right)

def hashDigestC (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16) (wotsCtr : Bytes 3) :
    OracleComp HashSpec (BitVec 256) :=
  HashSpec.query (qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) msgRoot wotsCtr)

def hashPrf2Cp (pos : BitVec 43) (pairIdx : Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × Bytes 16) :=
  splitPrf2 <$> HashSpec.query (qPrf2Cp (pos48 pos) (addr16 pairIdx) sk)

def hashCpChain (pos : BitVec 43) (leafIdx step : Nat) (x : Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$> HashSpec.query
    (qCpChain (pos48 pos) (addr16 leafIdx) (addr16 (leafIdx / 2 ^ 16)) (addr16 step) x)

def hashCpNode (pos : BitVec 43) (height nodeIdx : Nat) (left right : Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$> HashSpec.query (qCpNode (pos48 pos) (addr16 height) (addr16 nodeIdx) left right)

end ShrincsGolfCandidate.W3.Spec
