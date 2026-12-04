import ShrincsGolfCandidate.Wct5.R117CounterCodec
import ShrincsGolfCandidate.Wct5.Codebook

/-! Bit-exact H43 signature layout for 211 nodes and a 141-bit counter field. -/
namespace ShrincsGolfCandidate.Wct5.R117SignatureCodec

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolf


abbrev PublicWire := BitVec (8 * 3436)

structure ParsedSig where
  r : BitVec 128
  nodes : Fin 211 → BitVec 129
  ctrFts : BitVec 28
  ctrsHt : Fin 5 → BitVec 24
  deriving DecidableEq

/-- Offsets count from the least-significant bit of the little-endian serialization. -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 128 then p.r.getLsbD i
  else if i < 27136 then
    let k := (i - 128) / 128
    if hk : k < 211 then (p.nodes ⟨k, hk⟩).getLsbD ((i - 128) % 128) else false
  else if i < 27347 then
    if hk : i - 27136 < 211 then (p.nodes ⟨i - 27136, hk⟩).getLsbD 128 else false
  else R117CounterCodec.counterBit p.ctrFts p.ctrsHt (i-27347)

def encodeSig (p : ParsedSig) : PublicWire := bitVecOfFn (8 * 3436) (sigBit p)

def randomizer (b : PublicWire) : BitVec 128 := b.extractLsb' 0 128

def node (b : PublicWire) (k : Fin 211) : BitVec 129 :=
  BitVec.cons (b.getLsbD (27136 + k.val)) (b.extractLsb' (128 + 128 * k.val) 128)

def publicHigh (b : PublicWire) : BitVec 45 := b.extractLsb' 27347 45

def publicFtsLow (b : PublicWire) : BitVec 16 := b.extractLsb' 27392 16

def publicHtLow (b : PublicWire) (i : Fin 5) : BitVec 16 := b.extractLsb' (27408 + 16*i.val) 16

def decodeSig (b : PublicWire) : Option ParsedSig := some {
  r := randomizer b, nodes := node b,
  ctrFts := R117CounterCodec.ftsFrom (publicHigh b) (publicFtsLow b),
  ctrsHt := R117CounterCodec.htFrom (publicHigh b) (publicHtLow b) }

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (bound : i < 27488) :
    (encodeSig p).getLsbD i = sigBit p i := getLsbD_bitVecOfFn _ _ _ bound

@[simp] theorem randomizer_encode (p : ParsedSig) : randomizer (encodeSig p) = p.r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [randomizer, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_pos hi]

@[simp] theorem node_encode (p : ParsedSig) (k : Fin 211) : node (encodeSig p) k = p.nodes k := by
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
    have hs : 27136 + k.val - 27136 = k.val := by omega
    simp only [hs, hk, ↓reduceDIte]

theorem publicHigh_encode (p : ParsedSig) : publicHigh (encodeSig p) = BitVec.ofNat 45 (R117CounterCodec.high p.ctrFts p.ctrsHt) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [publicHigh, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have ix : 27347 + i - 27347 = i := by omega
  rw [ix, R117CounterCodec.counterBit, if_pos hi]

theorem publicFtsLow_encode (p : ParsedSig) : publicFtsLow (encodeSig p) = p.ctrFts.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [publicFtsLow, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    R117CounterCodec.counterBit, if_neg (by omega), if_pos (by omega)]
  exact congrArg _ (by omega : 27392 + i - 27347 - 45 = i)

theorem publicHtLow_encode (p : ParsedSig) (j : Fin 5) : publicHtLow (encodeSig p) j = (p.ctrsHt j).extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj := j.isLt
  simp only [publicHtLow, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_encodeSig _ _ (by omega), sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    R117CounterCodec.counterBit, if_neg (by omega), if_neg (by omega)]
  have hd : (27408 + 16*j.val + i - 27347 - 61) / 16 = j.val := by omega
  have hm : (27408 + 16*j.val + i - 27347 - 61) % 16 = i := by omega
  rw [hd, hm, dif_pos hj]

def Encodable (p : ParsedSig) : Prop := R117CounterCodec.Fits p.ctrFts p.ctrsHt

theorem decodeSig_encodeSig (p : ParsedSig) (fits : Encodable p) : decodeSig (encodeSig p) = some p := by
  have hn : node (encodeSig p) = p.nodes := funext (node_encode p)
  have hl : publicHtLow (encodeSig p) = fun j => (p.ctrsHt j).extractLsb' 0 16 := funext (publicHtLow_encode p)
  have hh : R117CounterCodec.htFrom (BitVec.ofNat 45 (R117CounterCodec.high p.ctrFts p.ctrsHt))
      (fun j => (p.ctrsHt j).extractLsb' 0 16) = p.ctrsHt := funext (R117CounterCodec.htFrom_high fits)
  simp only [decodeSig, randomizer_encode, hn, publicHigh_encode, publicFtsLow_encode, hl,
    R117CounterCodec.ftsFrom_high fits, hh]

private theorem low_bit_index (j : Nat) (h : j < 61) : j - 45 < 16 := by omega

theorem encodeSig_of_decodeSig {b : PublicWire} {p : ParsedSig} (accepted : decodeSig b = some p) : encodeSig p = b := by
  unfold decodeSig at accepted
  injection accepted with eq
  subst p
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 27488 at hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold sigBit
  by_cases hr : i < 128
  · simp [hr, randomizer]
  · by_cases hlow : i < 27136
    · have hk : (i-128)/128 < 211 := by omega
      have hm : (i-128)%128 < 128 := Nat.mod_lt _ (by decide)
      have hn : (i-128)%128 ≠ 128 := by omega
      have hindex : 128 + 128 * ((i-128)/128) + (i-128)%128 = i := by omega
      simp [hr, hlow, hk, node, BitVec.getLsbD_cons, hn, hm, hindex]
    · by_cases hhigh : i < 27347
      · have hk : i-27136 < 211 := by omega
        have hindex : 27136 + (i-27136) = i := by omega
        simp only [hr, hlow, hhigh, hk, ↓reduceIte, ↓reduceDIte, node, BitVec.getLsbD_cons, hindex]
      · simp only [hr, hlow, hhigh, ↓reduceIte, R117CounterCodec.counterBit]
        by_cases x : i-27347 < 45
        · have hx : 27347 + (i-27347) = i := by omega
          simp only [x, ↓reduceIte, R117CounterCodec.high_from, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            publicHigh, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, hx]
        · by_cases y : i-27347 < 61
          · have hb : i-27347-45 < 16 := low_bit_index _ y
            have hx : 27392 + (i-27347-45) = i := by clear * - x; omega
            have h := congrArg (fun z : BitVec 16 => z.getLsbD (i-27347-45))
              (R117CounterCodec.low_ftsFrom (publicHigh b) (publicFtsLow b))
            simpa only [x, y, ↓reduceIte, publicFtsLow, BitVec.getLsbD_extractLsb', hb,
              decide_true, Bool.true_and, Nat.zero_add, hx] using h
          · have hj : (i-27347-61)/16 < 5 := by clear * - hi; omega
            have hb : (i-27347-61)%16 < 16 := Nat.mod_lt _ (by decide)
            have hx : 27408 + 16*((i-27347-61)/16) + (i-27347-61)%16 = i := by clear * - y; omega
            have h := congrArg (fun z : BitVec 16 => z.getLsbD ((i-27347-61)%16))
              (R117CounterCodec.low_htFrom (publicHigh b) (publicHtLow b) ⟨_, hj⟩)
            simpa only [x, y, ↓reduceIte, hj, ↓reduceDIte, publicHtLow, BitVec.getLsbD_extractLsb', hb,
              decide_true, Bool.true_and, Nat.zero_add, hx] using h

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

def decodeSig (b : Bytes S_BYTES) : Option ParsedSig := some (parsedAt b)

def Encodable (p : ParsedSig) : Prop := R117CounterCodec.Fits p.ctrFts p.ctrsHt

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (h : i < 8*S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i := R117SignatureCodec.getLsbD_encodeSig _ _ h

theorem decodeSig_encodeSig (p : ParsedSig) (h : Encodable p) : decodeSig (encodeSig p) = some p :=
  congrArg (Option.map parsedOfWire) (R117SignatureCodec.decodeSig_encodeSig p.toWire h)

theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) : encodeSig p = sig := by
  have hh := congrArg (Option.map ParsedSig.toWire) h
  exact R117SignatureCodec.encodeSig_of_decodeSig (b := sig) (p := p.toWire) hh

theorem decodeSig_inj {a b : Bytes S_BYTES} {p : ParsedSig} (ha : decodeSig a = some p) (hb : decodeSig b = some p) :
    a = b := by rw [← encodeSig_of_decodeSig ha, encodeSig_of_decodeSig hb]

end ShrincsGolfCandidate.Wct5.Scheme
