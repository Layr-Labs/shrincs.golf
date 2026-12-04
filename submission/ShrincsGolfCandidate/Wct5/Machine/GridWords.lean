import ShrincsGolfCandidate.Wct5.R117CounterCodec

namespace ShrincsGolfCandidate.Wct5.Machine.GridWords

abbrev W := BitVec 64

/-- The two shifts used by the assembler's take macro. -/
def take (x : W) (pos n : Nat) : W :=
  if pos+n < 64 then (x <<< (64-pos-n)) >>> (64-n) else x >>> pos

def field (x : W) (pos n out : Nat) : W := take x pos n <<< out

def sign0 (a b _c _h : W) : W :=
  take a 0 20 ||| field a 23 13 20 ||| field a 51 13 33 ||| field b 11 13 46 ||| field b 35 5 59

def sign1 (_a b c h : W) : W :=
  take b 40 8 ||| field b 59 5 8 ||| field c 0 8 13 ||| field c 19 13 21 ||| (h <<< 34)

def sign2 (_a _b _c h : W) : W := h >>> 30

def verify0 (a _b _c fhi _hiBytes : W) : W :=
  take a 0 20 ||| field a 20 13 23 ||| (fhi <<< 36) ||| field a 33 13 51

def verify1 (a b _c _fhi hiBytes : W) : W :=
  field hiBytes 0 8 0 ||| field a 46 13 11 ||| field hiBytes 8 8 24 |||
    field a 59 5 35 ||| field b 0 8 40 ||| field hiBytes 16 8 48 ||| field b 8 5 59

def verify2 (_a b _c _fhi hiBytes : W) : W :=
  field b 13 8 0 ||| field hiBytes 24 8 8 ||| field b 21 13 19 ||| field hiBytes 32 8 32

def oldF (a : W) : BitVec 28 := a.extractLsb' 20 28

def oldHt (a b c : W) (i : Fin 5) : BitVec 24 :=
  (c ++ b ++ a).extractLsb' (48 + 24*i.val) 24

def combinedHigh (a b c : W) : W :=
  BitVec.ofNat 64 (R117CounterCodec.high (oldF a) (oldHt a b c))

def wireHigh (b c : W) : BitVec 44 :=
  (c.extractLsb' 0 8 ++ b.extractLsb' 34 30).setWidth 44
def fhiWord (h : BitVec 44) : W := BitVec.ofNat 64 (h.toNat % 696)
def gap (h : BitVec 44) (i : Fin 5) : BitVec 8 :=
  BitVec.ofNat 8 ((R117CounterCodec.unpackGaps h).getD (4-i.val) 0)
def hiBytes (h : BitVec 44) : W :=
  0#24 ++ gap h 4 ++ gap h 3 ++ gap h 2 ++ gap h 1 ++ gap h 0

def legacy0 (a b c : W) : W := verify0 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))
def legacy1 (a b c : W) : W := verify1 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))
def legacy2 (a b c : W) : W := verify2 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))

end ShrincsGolfCandidate.Wct5.Machine.GridWords
