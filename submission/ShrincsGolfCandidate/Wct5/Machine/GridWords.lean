import ShrincsGolfCandidate.Wct5.R117CounterCodec

namespace ShrincsGolfCandidate.Wct5.Machine.GridWords

abbrev W := BitVec 64

/-- The two shifts used by the assembler's take macro. -/
def take (x : W) (pos n : Nat) : W :=
  if pos+n < 64 then (x <<< (64-pos-n)) >>> (64-n) else x >>> pos

def field (x : W) (pos n out : Nat) : W := take x pos n <<< out

def sign0 (a b _c _h : W) : W :=
  take a 0 36 ||| field a 48 16 36 ||| field b 8 12 52

def sign1 (_a b c h : W) : W :=
  field b 20 4 0 ||| field b 32 16 4 ||| field b 56 8 20 |||
    field c 0 8 28 ||| field c 16 16 36 ||| (h <<< 52)

def sign2 (_a _b _c h : W) : W := h >>> 12

def verify0 (a _b _c fhi _hiBytes : W) : W :=
  take a 0 36 ||| (fhi <<< 36) ||| field a 36 16 48

def verify1 (a b _c _fhi hiBytes : W) : W :=
  field hiBytes 0 8 0 ||| field a 52 12 8 ||| field b 0 4 20 |||
    field hiBytes 8 8 24 ||| field b 4 16 32 ||| field hiBytes 16 8 48 ||| field b 20 8 56

def verify2 (_a b _c _fhi hiBytes : W) : W :=
  field b 28 8 0 ||| field hiBytes 24 8 8 ||| field b 36 16 16 ||| field hiBytes 32 8 32

def oldF (a : W) : BitVec 28 := a.extractLsb' 20 28

def oldHt (a b c : W) (i : Fin 5) : BitVec 24 :=
  (c ++ b ++ a).extractLsb' (48 + 24*i.val) 24

def combinedHigh (a b c : W) : W :=
  BitVec.ofNat 64 (R117CounterCodec.high (oldF a) (oldHt a b c))

def wireHigh (b c : W) : BitVec 36 := c.extractLsb' 0 24 ++ b.extractLsb' 52 12
def fhiWord (h : BitVec 36) : W := BitVec.ofNat 64 (h.toNat % 696)
def gap (h : BitVec 36) (i : Fin 5) : BitVec 8 :=
  BitVec.ofNat 8 ((R117CounterCodec.unpackGaps h).getD (4-i.val) 0)
def hiBytes (h : BitVec 36) : W :=
  0#24 ++ gap h 4 ++ gap h 3 ++ gap h 2 ++ gap h 1 ++ gap h 0

def legacy0 (a b c : W) : W := verify0 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))
def legacy1 (a b c : W) : W := verify1 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))
def legacy2 (a b c : W) : W := verify2 a b c (fhiWord (wireHigh b c)) (hiBytes (wireHigh b c))

end ShrincsGolfCandidate.Wct5.Machine.GridWords
