import ShrincsGolfCandidate.Wct5.R117CounterCodec
import ShrincsGolfCandidate.Wct5.Codebook

/-! Bit-exact H42 signature layout for 212 nodes and a 132-bit counter field. -/
namespace ShrincsGolfCandidate.Wct5.R117SignatureCodec

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolf


abbrev PublicWire := BitVec (8 * 3451)

structure ParsedSig where
  r : BitVec 128
  nodes : Fin 212 → BitVec 129
  ctrFts : BitVec 28
  ctrsHt : Fin 5 → BitVec 24
  deriving DecidableEq

/-- Offsets count from the least-significant bit of the little-endian serialization. -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 128 then p.r.getLsbD i
  else if i < 27264 then
    let k := (i - 128) / 128
    if hk : k < 212 then (p.nodes ⟨k, hk⟩).getLsbD ((i - 128) % 128) else false
  else if i < 27476 then
    if hk : i - 27264 < 212 then (p.nodes ⟨i - 27264, hk⟩).getLsbD 128 else false
  else R117CounterCodec.counterBit p.ctrFts p.ctrsHt (i-27476)

def encodeSig (p : ParsedSig) : PublicWire := bitVecOfFn (8 * 3451) (sigBit p)

def randomizer (b : PublicWire) : BitVec 128 := b.extractLsb' 0 128

def node (b : PublicWire) (k : Fin 212) : BitVec 129 :=
  BitVec.cons (b.getLsbD (27264 + k.val)) (b.extractLsb' (128 + 128 * k.val) 128)

def publicHigh (b : PublicWire) : BitVec 36 := b.extractLsb' 27572 36

def publicFtsLow (b : PublicWire) : BitVec 16 := b.extractLsb' 27476 16

def publicHtLow (b : PublicWire) (i : Fin 5) : BitVec 16 := b.extractLsb' (27492 + 16*i.val) 16

def parsedAt (b : PublicWire) : ParsedSig := {
  r := randomizer b, nodes := node b,
  ctrFts := R117CounterCodec.ftsFrom (publicHigh b) (publicFtsLow b),
  ctrsHt := R117CounterCodec.htFrom (publicHigh b) (publicHtLow b) }

def decodeSig (b : PublicWire) : Option ParsedSig :=
  if R117CounterCodec.validHigh (publicHigh b) then some (parsedAt b) else none

theorem decodeSig_eq_none_iff (b : PublicWire) : decodeSig b = none ↔ ¬ R117CounterCodec.validHigh (publicHigh b) := by
  by_cases h : R117CounterCodec.validHigh (publicHigh b) <;> simp [decodeSig, h]

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (bound : i < 27608) :
    (encodeSig p).getLsbD i = sigBit p i := getLsbD_bitVecOfFn _ _ _ bound

@[simp] theorem randomizer_encode (p : ParsedSig) : randomizer (encodeSig p) = p.r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [randomizer, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_pos hi]

@[simp] theorem node_encode (p : ParsedSig) (k : Fin 212) : node (encodeSig p) k = p.nodes k := by
  have hk := k.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases low : i < 128
  · have ne : i ≠ 128 := by omega
    simp only [node, BitVec.getLsbD_cons, ne, ↓reduceIte, BitVec.getLsbD_extractLsb', low,
      decide_true, Bool.true_and]
    rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_pos (by omega)]
    dsimp only
    have hd : (128 + 128 * k.val + i - 128) / 128 = k.val := by omega
    have hm : (128 + 128 * k.val + i - 128) % 128 = i := by omega
    rw [hd, hm, dif_pos hk]
  · have eq : i = 128 := by omega
    subst i
    simp only [node, BitVec.getLsbD_cons, ↓reduceIte]
    rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hs : 27264 + k.val - 27264 = k.val := by omega
    simp only [hs, hk, ↓reduceDIte]

theorem publicHigh_encode (p : ParsedSig) : publicHigh (encodeSig p) = BitVec.ofNat 36 (R117CounterCodec.high p.ctrFts p.ctrsHt) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [publicHigh, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    R117CounterCodec.counterBit, if_neg (by omega), if_neg (by omega)]
  exact congrArg _ (by omega : 27572 + i - 27476 - 96 = i)

theorem publicFtsLow_encode (p : ParsedSig) : publicFtsLow (encodeSig p) = p.ctrFts.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [publicFtsLow, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    R117CounterCodec.counterBit, if_pos (by omega)]
  exact congrArg _ (by omega : 27476 + i - 27476 = i)

theorem publicHtLow_encode (p : ParsedSig) (j : Fin 5) : publicHtLow (encodeSig p) j = (p.ctrsHt j).extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj := j.isLt
  simp only [publicHtLow, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    R117CounterCodec.counterBit, if_neg (by omega), if_pos (by omega)]
  have hd : (27492 + 16*j.val + i - 27476 - 16) / 16 = j.val := by omega
  have hm : (27492 + 16*j.val + i - 27476 - 16) % 16 = i := by omega
  rw [hd, hm, dif_pos hj]

def Encodable (p : ParsedSig) : Prop := R117CounterCodec.Fits p.ctrFts p.ctrsHt

theorem decodeSig_encodeSig (p : ParsedSig) (fits : Encodable p) : decodeSig (encodeSig p) = some p := by
  have hn : node (encodeSig p) = p.nodes := funext (node_encode p)
  have hl : publicHtLow (encodeSig p) = fun j => (p.ctrsHt j).extractLsb' 0 16 := funext (publicHtLow_encode p)
  have hh : R117CounterCodec.htFrom (BitVec.ofNat 36 (R117CounterCodec.high p.ctrFts p.ctrsHt))
      (fun j => (p.ctrsHt j).extractLsb' 0 16) = p.ctrsHt := funext (R117CounterCodec.htFrom_high fits)
  have hv : R117CounterCodec.validHigh (publicHigh (encodeSig p)) := by
    rw [publicHigh_encode]; exact R117CounterCodec.validHigh_high fits
  rw [decodeSig, if_pos hv]
  simp only [parsedAt, randomizer_encode, hn, publicHigh_encode, publicFtsLow_encode, hl,
    R117CounterCodec.ftsFrom_high fits, hh]

theorem encodeSig_of_decodeSig {b : PublicWire} {p : ParsedSig} (accepted : decodeSig b = some p) : encodeSig p = b := by
  have valid : R117CounterCodec.validHigh (publicHigh b) := by
    by_contra hn; simp [decodeSig, hn] at accepted
  rw [decodeSig, if_pos valid] at accepted
  injection accepted with eq
  subst p
  unfold parsedAt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 27608 at hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold sigBit
  by_cases hr : i < 128
  · simp [hr, randomizer]
  · by_cases hlow : i < 27264
    · have hk : (i-128)/128 < 212 := by omega
      have hm : (i-128)%128 < 128 := Nat.mod_lt _ (by decide)
      have hn : (i-128)%128 ≠ 128 := by omega
      have hindex : 128 + 128 * ((i-128)/128) + (i-128)%128 = i := by omega
      simp [hr, hlow, hk, node, BitVec.getLsbD_cons, hn, hm, hindex]
    · by_cases hhigh : i < 27476
      · have hk : i-27264 < 212 := by omega
        have hindex : 27264 + (i-27264) = i := by omega
        simp only [hr, hlow, hhigh, hk, ↓reduceIte, ↓reduceDIte, node, BitVec.getLsbD_cons, hindex]
      · simp only [hr, hlow, hhigh, ↓reduceIte, R117CounterCodec.counterBit]
        by_cases x : i-27476 < 16
        · have hx : 27476 + (i-27476) = i := by omega
          have h := congrArg (fun z : BitVec 16 => z.getLsbD (i-27476))
            (R117CounterCodec.low_ftsFrom (publicHigh b) (publicFtsLow b))
          simpa only [x, ↓reduceIte, publicFtsLow, BitVec.getLsbD_extractLsb', decide_true,
            Bool.true_and, Nat.zero_add, hx] using h
        · by_cases y : i-27476 < 96
          · have hj : (i-27476-16)/16 < 5 := by omega
            have hb : (i-27476-16)%16 < 16 := Nat.mod_lt _ (by decide)
            have hx : 27492 + 16*((i-27476-16)/16) + (i-27476-16)%16 = i := by omega
            have h := congrArg (fun z : BitVec 16 => z.getLsbD ((i-27476-16)%16))
              (R117CounterCodec.low_htFrom (publicHigh b) (publicHtLow b) ⟨_, hj⟩)
            simpa only [x, y, ↓reduceIte, hj, ↓reduceDIte, publicHtLow, BitVec.getLsbD_extractLsb', hb,
              decide_true, Bool.true_and, Nat.zero_add, hx] using h
          · have hb : i-27476-96 < 36 := by omega
            have hx : 27572 + (i-27476-96) = i := by omega
            simp only [x, y, ↓reduceIte]
            rw [R117CounterCodec.high_from _ _ _ valid]
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, publicHigh, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hx]

theorem decodeSig_inj {s1 s2 : PublicWire} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

end ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.Scheme

open ShrincsGolf ShrincsGolfCandidate.Wct5

structure ParsedSig where
  r : BitVec 128
  nodes : Fin TOTAL_NODES → Node
  ctrFts : BitVec 28
  ctrsHt : Fin D_LAYERS → BitVec 24
  deriving DecidableEq

def ParsedSig.toWire (p : ParsedSig) : R117SignatureCodec.ParsedSig := ⟨p.r,p.nodes,p.ctrFts,p.ctrsHt⟩

def parsedOfWire (b : R117SignatureCodec.ParsedSig) : ParsedSig := ⟨b.r,b.nodes,b.ctrFts,b.ctrsHt⟩

def sigBit (p : ParsedSig) (i : Nat) : Bool := R117SignatureCodec.sigBit p.toWire i

def encodeSig (p : ParsedSig) : Bytes S_BYTES := R117SignatureCodec.encodeSig p.toWire

def parsedAt (b : Bytes S_BYTES) : ParsedSig :=
  ⟨R117SignatureCodec.randomizer b, R117SignatureCodec.node b,
    R117CounterCodec.ftsFrom (R117SignatureCodec.publicHigh b) (R117SignatureCodec.publicFtsLow b),
    R117CounterCodec.htFrom (R117SignatureCodec.publicHigh b) (R117SignatureCodec.publicHtLow b)⟩

def decodeSig (b : Bytes S_BYTES) : Option ParsedSig := (R117SignatureCodec.decodeSig b).map parsedOfWire

theorem decodeSig_of_valid (b : Bytes S_BYTES) (h : R117CounterCodec.validHigh (R117SignatureCodec.publicHigh b)) :
    decodeSig b = some (parsedAt b) := by
  have hr : R117SignatureCodec.decodeSig b = some (R117SignatureCodec.parsedAt b) := if_pos h
  exact congrArg (Option.map parsedOfWire) hr

theorem decodeSig_eq_none_iff (b : Bytes S_BYTES) :
    decodeSig b = none ↔ ¬ R117CounterCodec.validHigh (R117SignatureCodec.publicHigh b) := by
  rw [decodeSig, Option.map_eq_none_iff]
  exact R117SignatureCodec.decodeSig_eq_none_iff b

def Encodable (p : ParsedSig) : Prop := R117CounterCodec.Fits p.ctrFts p.ctrsHt

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (h : i < 8*S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i := R117SignatureCodec.getLsbD_encodeSig _ _ h

theorem decodeSig_encodeSig (p : ParsedSig) (h : Encodable p) : decodeSig (encodeSig p) = some p :=
  congrArg (Option.map parsedOfWire) (R117SignatureCodec.decodeSig_encodeSig p.toWire h)

theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) : encodeSig p = sig := by
  unfold decodeSig at h
  cases hh : R117SignatureCodec.decodeSig sig with
  | none => simp [hh] at h
  | some q =>
    rw [hh] at h
    injection h with hp
    subst p
    exact R117SignatureCodec.encodeSig_of_decodeSig hh

theorem decodeSig_inj {a b : Bytes S_BYTES} {p : ParsedSig} (ha : decodeSig a = some p) (hb : decodeSig b = some p) :
    a = b := by rw [← encodeSig_of_decodeSig ha, encodeSig_of_decodeSig hb]

end ShrincsGolfCandidate.Wct5.Scheme
