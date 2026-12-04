import ShrincsGolfCandidate.W2.Spec.Frame

/-!
# Wave 2 Tweakable Hash Primitives (`OracleComp HashSpec`)

Typed oracle calls over the 11 domain-separated queries in `Frame.lean`. Each primitive issues
exactly one `HashSpec.query` and slices its 256-bit output into the expected type (`Bytes 16`,
`Bytes 16 × Bytes 16`, `Bytes 17`, or `BitVec 256`).
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp

/-! ### Output slicers and address coercions -/

def trunc128 (x : BitVec 256) : Bytes 16 := x.extractLsb' 0 128
/-- 134-bit randomizer (bits `0..133` of the `qR` output), zero-extended to `Bytes 17`. -/
def truncR (x : BitVec 256) : Bytes 17 := (x.extractLsb' 0 134).setWidth 136

theorem truncR_lt (x : BitVec 256) : (truncR x).toNat < 2 ^ 134 := by
  simp only [truncR, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
def splitPrf2 (x : BitVec 256) : Bytes 16 × Bytes 16 :=
  (x.extractLsb' 0 128, x.extractLsb' 128 128)

def layerByte (l : Fin 5) : Byte := BitVec.ofNat 8 l.val
def addr48 (n : Nat) : BitVec 48 := BitVec.ofNat 48 n
def addr16 (n : Nat) : BitVec 16 := BitVec.ofNat 16 n
def pos48 (pos : BitVec 44) : BitVec 48 := pos.setWidth 48

theorem layerByte_inj {l₁ l₂ : Fin 5} (h : layerByte l₁ = layerByte l₂) : l₁ = l₂ := by
  have h' := congrArg BitVec.toNat h
  simp only [layerByte, BitVec.toNat_ofNat] at h'
  have h1 : l₁.val < 2 ^ 8 := by omega
  have h2 : l₂.val < 2 ^ 8 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
  exact Fin.ext h'

theorem pos48_inj {p₁ p₂ : BitVec 44} (h : pos48 p₁ = pos48 p₂) : p₁ = p₂ := by
  have h' := congrArg BitVec.toNat h
  simp only [pos48, BitVec.toNat_setWidth] at h'
  have h1 : p₁.toNat < 2 ^ 48 := Nat.lt_trans p₁.isLt (by decide)
  have h2 : p₂.toNat < 2 ^ 48 := Nat.lt_trans p₂.isLt (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
  exact BitVec.eq_of_toNat_eq h'

theorem leafLoHi_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hlo : addr16 (a % 65536) = addr16 (b % 65536))
    (hhi : addr16 (a / 65536) = addr16 (b / 65536)) : a = b := by
  have h1 := congrArg BitVec.toNat hlo
  have h2 := congrArg BitVec.toNat hhi
  simp only [addr16, BitVec.toNat_ofNat] at h1 h2
  have ha1 : a % 65536 < 2 ^ 16 := by omega
  have hb1 : b % 65536 < 2 ^ 16 := by omega
  have ha2 : a / 65536 < 2 ^ 16 := by omega
  have hb2 : b / 65536 < 2 ^ 16 := by omega
  rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1
  rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h2
  omega

/-! ### Typed oracle primitives -/

def hashR (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Bytes 17) :=
  truncR <$> HashSpec.query (qR sk msg)

def hashHmsg (powCtr : Bytes 4) (msg : Message) (r : Bytes 17) :
    OracleComp HashSpec (BitVec 256) :=
  HashSpec.query (qHmsg powCtr msg r)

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

def hashPrf2Pors (pos : BitVec 44) (pairIdx : Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × Bytes 16) :=
  splitPrf2 <$>
    HashSpec.query (qPrf2Pors (pos48 pos) (addr16 pairIdx) sk)

def hashPorsLeaf (pos : BitVec 44) (leafIdx : Nat) (skVal : Bytes 16) :
    OracleComp HashSpec (Bytes 16) :=
  trunc128 <$>
    HashSpec.query (qPorsLeaf (pos48 pos) (addr16 (leafIdx % 65536)) (addr16 (leafIdx / 65536)) skVal)

def hashPorsNode (pos : BitVec 44) (height nodeIdx : Nat)
    (left right : Bytes 16) : OracleComp HashSpec (Bytes 16) :=
  trunc128 <$>
    HashSpec.query (qPorsNode (pos48 pos) (addr16 height) (addr16 nodeIdx) left right)

end ShrincsGolfCandidate.W2.Spec
