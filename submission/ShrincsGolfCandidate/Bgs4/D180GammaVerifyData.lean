import ShrincsGolfCandidate.Bgs4.D180GammaData

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-- The rank and bit position for every 256th row, as pairs of little-endian halfwords. -/
def d180VerifyAnchors : Nat := 0x2f125cf02d2458562a6e4b7827ac4514253040b223023e49203834c21d8e2ea31a882872186e258515ec224713901cf711f81b4c0fe4174b0d96146f0b7e117808fa0df306da0b630442070a0292054a00000000

def gammaVerifyByte (i : Nat) : Byte :=
  if i < 84 then BitVec.ofNat 8 (d180VerifyAnchors >>> (8 * i)) else gammaByte (i + 84)

def d180GammaVerifyData : List Byte := (List.range 1660).map gammaVerifyByte

theorem d180GammaVerifyData_length : d180GammaVerifyData.length = 1660 := by
  simp [d180GammaVerifyData]

theorem gammaVerifyByte_eq (i : Nat) (hi : i < 1660) :
    gammaVerifyByte i = d180GammaVerifyData.getD i 0#8 := by
  simp [d180GammaVerifyData, List.getD_eq_getElem?_getD, hi]

end ShrincsGolfCandidate.Bgs4
